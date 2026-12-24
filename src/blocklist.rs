//! Domain blocklist sourced from a hosts-file style URL. rdns downloads it
//! once, with [`download`], before it starts answering DNS.

use std::{collections::HashSet, error::Error, fmt, sync::RwLock, time::Duration};

/// URL of the hosts-format blocklist downloaded by default.
pub const DEFAULT_URL: &str = "https://raw.githubusercontent.com/StevenBlack/hosts/master/hosts";

/// How long the whole download may take, from the DNS lookup of the
/// list's host to the last byte of the body.
pub const DOWNLOAD_TIMEOUT: Duration = Duration::from_secs(60);

/// A thread-safe set of blocked domain names.
pub struct DNSBlocklist {
    store: RwLock<HashSet<String>>,
}

impl DNSBlocklist {
    /// An empty blocklist.
    #[cfg(test)]
    pub fn new() -> Self {
        Self::from_domains(HashSet::new())
    }

    /// A blocklist of `domains`, which must already be lowercase (as
    /// [`download`] returns them).
    pub fn from_domains(domains: HashSet<String>) -> Self {
        Self {
            store: RwLock::new(domains),
        }
    }

    /// Replaces the current set of domains with `domains`.
    #[cfg(test)]
    pub(crate) fn replace(&self, domains: HashSet<String>) {
        *self.store.write().unwrap() = domains;
    }

    /// Returns whether `domain` (dotted presentation form) or any name it
    /// is under is blocked: an entry `example.com` also blocks
    /// `ads.example.com`, but not `notexample.com`. Matching ignores ASCII
    /// case, as DNS does (RFC 4343).
    pub fn contains(&self, domain: &str) -> bool {
        let domain = domain.to_ascii_lowercase();
        let store = self.store.read().unwrap();
        let mut name = domain.as_str();
        loop {
            if store.contains(name) {
                return true;
            }
            match name.split_once('.') {
                Some((_, parent)) => name = parent,
                None => return false,
            }
        }
    }

    /// Returns the number of blocked domains.
    pub fn len(&self) -> usize {
        self.store.read().unwrap().len()
    }
}

/// Why the blocklist couldn't be downloaded.
#[derive(Debug)]
pub enum DownloadError {
    /// No complete answer within the timeout.
    TimedOut(Duration),
    /// The server answered with a status other than 2xx.
    Status(reqwest::StatusCode),
    /// The body has no `0.0.0.0 <domain>` entries: an error or captive
    /// portal page, say, served with 200.
    NoEntries { bytes: usize },
    /// Anything else: DNS lookup, connection, TLS or reading the body.
    Request(reqwest::Error),
}

impl fmt::Display for DownloadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::TimedOut(after) => write!(f, "no answer within {}s", after.as_secs_f64()),
            Self::Status(status) => write!(f, "the server answered HTTP {status}"),
            Self::NoEntries { bytes } => write!(
                f,
                "the list has no `0.0.0.0 <domain>` entries ({bytes} bytes received; \
                 an error page?)"
            ),
            Self::Request(e) => {
                // reqwest's own message is generic ("error sending request
                // for url ..."); the reason is in the source chain.
                write!(f, "{e}")?;
                let mut source = e.source();
                while let Some(s) = source {
                    write!(f, ": {s}")?;
                    source = s.source();
                }
                Ok(())
            }
        }
    }
}

impl Error for DownloadError {}

/// Downloads the hosts-format list at `url` and returns its domains,
/// lowercased. Fails if there is no complete answer within `timeout`, the
/// status isn't 2xx, or the list has no entries.
///
/// The list's host is looked up with the system resolver. On a machine
/// whose resolv.conf points at rdns itself, nothing is listening on the
/// DNS port yet (rdns binds it only after this succeeds), so that lookup is
/// refused at once and the resolver moves on to the next nameserver.
pub async fn download(url: &str, timeout: Duration) -> Result<HashSet<String>, DownloadError> {
    let classify = |e: reqwest::Error| {
        if e.is_timeout() {
            DownloadError::TimedOut(timeout)
        } else {
            DownloadError::Request(e)
        }
    };
    let builder = || reqwest::Client::builder().timeout(timeout);
    let client = match builder().build() {
        Ok(client) => client,
        // The system has no CA certificates (the Nix build sandbox, where
        // the tests run, has none). A plain-HTTP list doesn't need them.
        Err(_) if url.starts_with("http://") => builder()
            .tls_certs_only([])
            .build()
            .map_err(DownloadError::Request)?,
        Err(e) => return Err(DownloadError::Request(e)),
    };
    let response = client.get(url).send().await.map_err(classify)?;
    let status = response.status();
    if !status.is_success() {
        return Err(DownloadError::Status(status));
    }
    let body = response.text().await.map_err(classify)?;
    let domains = parse_hosts(&body);
    if domains.is_empty() {
        return Err(DownloadError::NoEntries { bytes: body.len() });
    }
    Ok(domains)
}

/// Extracts the blocked domains from a hosts-format file body, lowercased.
fn parse_hosts(body: &str) -> HashSet<String> {
    body.lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .filter_map(|line| {
            // Hosts file format: `0.0.0.0 domain.com`
            let mut parts = line.split_whitespace();
            match (parts.next(), parts.next()) {
                (Some("0.0.0.0"), Some(domain)) => Some(domain.to_ascii_lowercase()),
                _ => None,
            }
        })
        .collect()
}

#[cfg(test)]
#[path = "spec/blocklist_spec.rs"]
mod spec;
