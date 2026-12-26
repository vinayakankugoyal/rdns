//! The upstream resolver: DNS over HTTPS (RFC 8484) or plain UDP.

use crate::packet::{DNSPacket, Question, set_id};
use reqwest::header::{ACCEPT, CONTENT_TYPE, HeaderValue};
use reqwest::{Client, ClientBuilder, StatusCode, Url, redirect};
use std::error::Error;
use std::io;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};
use std::str::FromStr;
use std::time::Duration;
use tokio::net::UdpSocket;

/// Resolver used unless `--resolver` says otherwise.
pub const DEFAULT_RESOLVER: &str = "https://1.1.1.1/dns-query";

/// Largest DNS message, over any transport. Upstream responses are read
/// in full up to this size, whatever EDNS size the client asked for.
const MAX_MESSAGE: usize = 65535;

/// Media type of a DNS message in an HTTP body (RFC 8484 §6).
const DNS_MESSAGE: HeaderValue = HeaderValue::from_static("application/dns-message");

/// While a query is waiting on an HTTP/2 connection that has gone quiet
/// for this long, the connection is pinged...
const PING_INTERVAL: Duration = Duration::from_secs(1);

/// ...and dropped if the ping isn't answered in this long. Together these
/// leave time to retry on a new connection before the client's query times
/// out. Without them, a connection that died silently (the machine slept,
/// the network changed) would swallow every query until TCP gave up on it,
/// many minutes later.
const PING_TIMEOUT: Duration = Duration::from_secs(2);

/// The `--resolver` argument: `https://<ip>/<path>` or `<ip>:<port>`.
#[derive(Clone, Debug, PartialEq)]
pub enum Resolver {
    Https(Url),
    Udp(SocketAddr),
}

impl FromStr for Resolver {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, String> {
        if let Ok(addr) = s.parse() {
            return Ok(Self::Udp(addr));
        }
        let url = Url::parse(s)
            .ok()
            .filter(|url| url.scheme() == "https")
            .ok_or("expected https://<ip>/<path> (encrypted) or <ip>:<port> (plaintext)")?;
        // Looking up a host name would need DNS, which on a machine that
        // resolves through rdns means asking rdns itself.
        let host = url.host_str().unwrap_or_default();
        let ip = host.trim_start_matches('[').trim_end_matches(']');
        if ip.parse::<IpAddr>().is_err() {
            return Err(format!(
                "the resolver's host must be an IP address, not {host:?}: \
                 rdns can't use DNS to find its own DNS server"
            ));
        }
        Ok(Self::Https(url))
    }
}

/// Where cache misses are sent. The transport is fixed at startup: a
/// failing HTTPS resolver is never swapped for plaintext.
pub enum Upstream {
    Https { client: Client, url: Url },
    Udp(SocketAddr),
}

impl Upstream {
    /// Fails if the system's CA certificates can't be loaded.
    pub fn new(resolver: Resolver) -> reqwest::Result<Self> {
        Ok(match resolver {
            Resolver::Https(url) => Self::Https {
                client: https_client().build()?,
                url,
            },
            Resolver::Udp(addr) => Self::Udp(addr),
        })
    }

    /// Whether datagrams from `source` come from the upstream resolver.
    pub fn is_udp_peer(&self, source: SocketAddr) -> bool {
        matches!(self, Self::Udp(addr) if *addr == source)
    }

    /// Sends the raw `query` upstream and waits up to `timeout` for the
    /// response that answers `question`. Returns the raw response, whose ID
    /// is not the client's, and its parsed form.
    pub async fn forward(
        &self,
        query: Vec<u8>,
        question: &Question,
        timeout: Duration,
    ) -> io::Result<(Vec<u8>, DNSPacket)> {
        let answer = async {
            match self {
                Self::Https { client, url } => forward_https(client, url, query, question).await,
                Self::Udp(addr) => forward_udp(*addr, query, question).await,
            }
        };
        tokio::time::timeout(timeout, answer)
            .await
            .map_err(|_| io::Error::new(io::ErrorKind::TimedOut, "upstream timed out"))?
    }
}

/// The HTTP client settings for DNS over HTTPS. Redirects and proxies are
/// off because either could name a host rdns would need DNS to find.
fn https_client() -> ClientBuilder {
    Client::builder()
        .redirect(redirect::Policy::none())
        .no_proxy()
        .http2_keep_alive_interval(PING_INTERVAL)
        .http2_keep_alive_timeout(PING_TIMEOUT)
}

/// Parses `raw` if it is a well-formed response with the given ID to
/// `question`.
fn parse_answer(raw: &[u8], id: u16, question: &Question) -> Option<DNSPacket> {
    DNSPacket::from_bytes(raw).filter(|response| {
        response.header.packet_id == id
            && response.header.qr == 1
            && response.questions.first() == Some(question)
    })
}

/// Each query gets its own socket on a kernel-chosen ephemeral port,
/// connected to the resolver (so datagrams from any other address are
/// discarded by the kernel), and a random transaction ID. Datagrams that
/// don't answer the question are ignored: they may be forged, and the
/// genuine answer may still come.
async fn forward_udp(
    resolver: SocketAddr,
    mut query: Vec<u8>,
    question: &Question,
) -> io::Result<(Vec<u8>, DNSPacket)> {
    let local: SocketAddr = if resolver.is_ipv4() {
        (Ipv4Addr::UNSPECIFIED, 0).into()
    } else {
        (Ipv6Addr::UNSPECIFIED, 0).into()
    };
    let socket = UdpSocket::bind(local).await?;
    socket.connect(resolver).await?;

    let id: u16 = rand::random();
    set_id(&mut query, id);
    socket.send(&query).await?;

    let mut buf = vec![0; MAX_MESSAGE];
    loop {
        let size = socket.recv(&mut buf).await?;
        if let Some(response) = parse_answer(&buf[..size], id, question) {
            return Ok((buf[..size].to_vec(), response));
        }
    }
}

/// TLS authenticates the resolver and HTTP pairs the response with the
/// request, so the transaction ID has no job here and is 0 (RFC 8484
/// §4.1).
async fn forward_https(
    client: &Client,
    url: &Url,
    mut query: Vec<u8>,
    question: &Question,
) -> io::Result<(Vec<u8>, DNSPacket)> {
    set_id(&mut query, 0);
    let raw = match post(client, url, query.clone()).await {
        // The pooled connection may have died since it was last used.
        // Repeating a DNS query is harmless, so try once more.
        Err(PostError::Http(e)) if !e.is_connect() => post(client, url, query).await,
        result => result,
    }
    .map_err(|e| io::Error::other(e.to_string()))?;
    let response = parse_answer(&raw, 0, question)
        .ok_or_else(|| io::Error::other("upstream's response doesn't answer the query"))?;
    Ok((raw, response))
}

/// Why a DNS-over-HTTPS exchange produced no DNS message.
enum PostError {
    Http(reqwest::Error),
    Status(StatusCode),
    NotDns,
    TooLarge,
}

impl From<reqwest::Error> for PostError {
    fn from(e: reqwest::Error) -> Self {
        Self::Http(e.without_url())
    }
}

impl std::fmt::Display for PostError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Http(e) => {
                // reqwest's message omits the cause, e.g. a bad certificate.
                write!(f, "{e}")?;
                let mut source = e.source();
                while let Some(cause) = source {
                    write!(f, ": {cause}")?;
                    source = cause.source();
                }
                Ok(())
            }
            Self::Status(status) => write!(f, "upstream answered HTTP {status}"),
            Self::NotDns => write!(f, "upstream's response isn't application/dns-message"),
            Self::TooLarge => write!(f, "upstream's response is over {MAX_MESSAGE} bytes"),
        }
    }
}

/// POSTs `query` to `url` and returns the DNS message in the response.
async fn post(client: &Client, url: &Url, query: Vec<u8>) -> Result<Vec<u8>, PostError> {
    let mut response = client
        .post(url.clone())
        .header(CONTENT_TYPE, DNS_MESSAGE)
        .header(ACCEPT, DNS_MESSAGE)
        .body(query)
        .send()
        .await?;
    if response.status() != StatusCode::OK {
        return Err(PostError::Status(response.status()));
    }
    if response.headers().get(CONTENT_TYPE) != Some(&DNS_MESSAGE) {
        return Err(PostError::NotDns);
    }
    let mut body = Vec::new();
    while let Some(chunk) = response.chunk().await? {
        if body.len() + chunk.len() > MAX_MESSAGE {
            return Err(PostError::TooLarge);
        }
        body.extend_from_slice(&chunk);
    }
    Ok(body)
}

#[cfg(test)]
impl Upstream {
    /// DNS over cleartext HTTP/2 with the same client settings, for tests
    /// on loopback. No CA certificates: the Nix build sandbox has none.
    pub fn cleartext_for_tests(url: &str) -> Self {
        Self::Https {
            client: https_client()
                .tls_certs_only([])
                .http2_prior_knowledge()
                .build()
                .unwrap(),
            url: url.parse().unwrap(),
        }
    }
}
