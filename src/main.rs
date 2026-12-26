//! A caching, blocklisting DNS forwarder with Prometheus metrics and a TUI.

use crate::blocklist::DNSBlocklist;
use crate::cache::DNSCache;
use crate::packet::{
    DNSPacket, MAX_UDP_PAYLOAD, OPCODE_QUERY, RCODE_NOERROR, RCODE_NOTIMP, RCODE_SERVFAIL, Z_CD,
    set_id,
};
use crate::upstream::{Resolver, Upstream};
use chrono::Local;
use clap::Parser;
use std::io;
use std::net::SocketAddr;
use std::sync::Arc;
use std::time::{Duration, Instant};
use tokio::net::UdpSocket;
use tokio::sync::broadcast;
use warp::Filter;

mod blocklist;
mod cache;
mod metrics;
mod packet;
mod tui;
mod upstream;

#[cfg(test)]
#[path = "spec/forwarder_spec.rs"]
mod forwarder_spec;

/// Port the Prometheus metrics endpoint listens on.
const METRICS_PORT: u16 = 3030;

/// Capacity of the broadcast channel used for log lines.
const LOG_CHANNEL_CAPACITY: usize = 100;

/// How long to wait for the upstream resolver before answering SERVFAIL.
const UPSTREAM_TIMEOUT: Duration = Duration::from_secs(5);

/// Interval between cache cleanup sweeps.
const CACHE_CLEANUP_INTERVAL: Duration = Duration::from_secs(10);

#[derive(Parser, Debug)]
#[command(author, version, about, long_about = None)]
struct Args {
    /// Upstream resolver: https://<ip>/<path> for DNS over HTTPS, or
    /// <ip>:<port> for plain DNS over UDP, which your ISP can read
    #[arg(short, long, default_value = upstream::DEFAULT_RESOLVER)]
    resolver: Resolver,

    /// Port to listen on for DNS requests
    #[arg(short, long, default_value_t = 53)]
    port: u16,

    /// Keep cache entries for at least this many seconds, even when record
    /// TTLs are shorter. Served TTLs still count down to 0.
    #[arg(long, default_value_t = 0)]
    min_cache_ttl: u32,

    /// Hosts-format blocklist to download at startup. rdns exits if it
    /// can't be downloaded or has no entries.
    #[arg(long, default_value = blocklist::DEFAULT_URL)]
    blocklist_url: String,

    /// Disable the TUI and run in headless mode
    #[arg(long, default_value_t = false)]
    no_tui: bool,
}

/// Shared state for the forwarder, cloned across tasks behind one `Arc`.
struct Server {
    /// Socket clients talk to us on.
    client_socket: UdpSocket,
    upstream: Upstream,
    /// How long to wait for the upstream before answering SERVFAIL.
    upstream_timeout: Duration,
    cache: DNSCache,
    /// Kept behind its own `Arc` so the TUI can hold a reference too.
    blocklist: Arc<DNSBlocklist>,
    log_tx: broadcast::Sender<String>,
}

impl Server {
    /// Sends a timestamped line to the log channel, ignoring the absence of
    /// subscribers (e.g. in headless mode).
    fn log(&self, message: impl AsRef<str>) {
        let timestamp = Local::now().format("%H:%M:%S");
        let _ = self
            .log_tx
            .send(format!("[{}] {}", timestamp, message.as_ref()));
    }

    /// Sends `response` to the client that sent `query`. If it is larger
    /// than the client can receive, sends an empty response with TC set
    /// instead.
    async fn reply(
        &self,
        query: &DNSPacket,
        response: Vec<u8>,
        client: SocketAddr,
    ) -> io::Result<()> {
        let response = if response.len() > query.udp_payload_limit() {
            query.truncated_bytes(response[3] & 0x0f)
        } else {
            response
        };
        self.client_socket.send_to(&response, client).await?;
        Ok(())
    }
}

/// Serves Prometheus metrics over HTTP on [`METRICS_PORT`].
async fn run_metrics_server() {
    let metrics_route = warp::path("metrics").and(warp::get()).map(|| {
        use prometheus::Encoder;
        let encoder = prometheus::TextEncoder::new();
        let mut buffer = Vec::new();
        if encoder.encode(&prometheus::gather(), &mut buffer).is_err() {
            return String::new();
        }
        String::from_utf8(buffer).unwrap_or_default()
    });
    warp::serve(metrics_route)
        .run(([0, 0, 0, 0], METRICS_PORT))
        .await;
}

/// Handles a single client query: answers from the blocklist or cache when
/// possible, otherwise forwards it upstream and relays the response.
async fn handle_dns_request(server: Arc<Server>, data: Vec<u8>, source: SocketAddr) {
    let start = Instant::now();
    let Some(packet) = DNSPacket::from_bytes(&data) else {
        return;
    };
    // Only queries are answered; stray responses are dropped.
    if packet.header.qr == 1 {
        return;
    }
    // rdns implements only standard queries. IQUERY, STATUS, NOTIFY,
    // UPDATE, ... get NOTIMP and are neither answered from the cache or
    // blocklist nor forwarded (RFC 1035 §4.1.1).
    if packet.header.opcode != OPCODE_QUERY {
        let response = packet.response_bytes(RCODE_NOTIMP, &[], &[], 0);
        let _ = server.reply(&packet, response, source).await;
        return;
    }
    let Some(question) = packet.questions.first() else {
        return;
    };
    let q_name = question.display_name();

    if packet.questions.len() > 1 {
        server.log(format!(
            "Received {} questions from {}, processing first",
            packet.questions.len(),
            source
        ));
    }

    if server.blocklist.contains(&q_name) {
        metrics::BLOCKED_REQUESTS.inc();
        record_latency(start);

        let answers: Vec<_> = question.to_blocked_answer().into_iter().collect();
        let response = packet.response_bytes(RCODE_NOERROR, &answers, &[], 0);
        match server.reply(&packet, response, source).await {
            Ok(()) => server.log(format!("[{}] {} -> BLOCKED", source, q_name)),
            Err(e) => server.log(format!("Failed to send blocked response: {}", e)),
        }
        return;
    }

    let dnssec_ok = packet.dnssec_ok();
    if let Some(hit) = server.cache.get(question, dnssec_ok) {
        metrics::CACHE_HITS.inc();
        let latency = record_latency(start);

        let cached = &hit.response;
        let response =
            packet.response_bytes(cached.rcode, &cached.answers, &cached.authorities, hit.age);
        match server.reply(&packet, response, source).await {
            Ok(()) => server.log(format!(
                "[{}] {} -> CACHE HIT ({}µs)",
                source,
                q_name,
                latency.as_micros()
            )),
            Err(e) => server.log(format!("Failed to send cached response: {}", e)),
        }
        return;
    }

    metrics::CACHE_MISSES.inc();

    let (mut raw, response) = match server
        .upstream
        .forward(data, question, server.upstream_timeout)
        .await
    {
        Ok(response) => response,
        Err(e) => {
            server.log(format!("[{}] {} -> SERVFAIL ({})", source, q_name, e));
            let response = packet.response_bytes(RCODE_SERVFAIL, &[], &[], 0);
            let _ = server.reply(&packet, response, source).await;
            return;
        }
    };
    let latency = record_latency(start);

    // Relay the upstream bytes untouched apart from the ID, so nothing is
    // lost or reshaped in re-serialization.
    set_id(&mut raw, packet.header.packet_id);
    if let Err(e) = server.reply(&packet, raw, source).await {
        server.log(format!("Failed to relay response: {}", e));
        return;
    }
    server.log(format!(
        "[{}] {} -> FORWARDED ({}ms)",
        source,
        q_name,
        latency.as_millis()
    ));

    // A CD=1 query asks the upstream not to validate DNSSEC, so its answer
    // may be data the upstream would refuse a CD=0 client. rdns doesn't
    // validate either, so caching it would hand it to clients that never
    // asked to skip validation (RFC 4035 §3.2.2).
    if packet.header.z & Z_CD == 0 {
        server.cache.insert(question.clone(), dnssec_ok, response);
    }
}

/// Records the time since `start` in the latency metrics and returns it.
fn record_latency(start: Instant) -> Duration {
    let latency = start.elapsed();
    metrics::RESPONSE_TIME.observe(latency.as_secs_f64());
    metrics::record_latency(latency.as_millis() as u64);
    latency
}

/// Periodically evicts expired cache entries.
async fn cleanup_cache(server: Arc<Server>) {
    loop {
        tokio::time::sleep(CACHE_CLEANUP_INTERVAL).await;
        server.cache.cleanup(Instant::now());
    }
}

#[tokio::main]
async fn main() -> io::Result<()> {
    let args = Args::parse();

    let upstream = match Upstream::new(args.resolver) {
        Ok(upstream) => upstream,
        Err(e) => {
            eprintln!("rdns: not starting: can't set up the HTTPS client: {e:?}");
            std::process::exit(1);
        }
    };

    // rdns doesn't answer DNS without its blocklist. A failed download is
    // fatal: exiting lets the service manager start rdns again later
    // (systemd: Restart=always), when the network may be up. The DNS port
    // is bound only afterwards, so a machine that resolves through rdns
    // itself has its queries refused, not left hanging, until then.
    let domains = match blocklist::download(&args.blocklist_url, blocklist::DOWNLOAD_TIMEOUT).await
    {
        Ok(domains) => domains,
        Err(e) => {
            eprintln!(
                "rdns: not starting: can't download the blocklist from {}: {}",
                args.blocklist_url, e
            );
            std::process::exit(1);
        }
    };
    eprintln!("rdns: blocklist loaded: {} domains", domains.len());

    let (log_tx, _) = broadcast::channel(LOG_CHANNEL_CAPACITY);

    let server = Arc::new(Server {
        client_socket: UdpSocket::bind(("0.0.0.0", args.port)).await?,
        upstream,
        upstream_timeout: UPSTREAM_TIMEOUT,
        cache: DNSCache::new(args.min_cache_ttl),
        blocklist: Arc::new(DNSBlocklist::from_domains(domains)),
        log_tx: log_tx.clone(),
    });

    tokio::spawn(run_metrics_server());

    tokio::spawn(cleanup_cache(Arc::clone(&server)));

    if !args.no_tui {
        let tui_blocklist = Arc::clone(&server.blocklist);
        let tui_rx = log_tx.subscribe();
        tokio::spawn(async move {
            if let Err(e) = tui::run(tui_rx, tui_blocklist).await {
                eprintln!("TUI error: {}", e);
            }
            // The TUI exiting (user pressed 'q') shuts down the whole app.
            std::process::exit(0);
        });
    }

    let mut buf = [0; MAX_UDP_PAYLOAD];
    loop {
        let (size, source) = server.client_socket.recv_from(&mut buf).await?;
        if server.upstream.is_udp_peer(source) {
            continue;
        }

        tokio::spawn(handle_dns_request(
            Arc::clone(&server),
            buf[..size].to_vec(),
            source,
        ));
    }
}
