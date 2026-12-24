//! Executable specification of blocklist parsing and matching
//! (see `docs/SPEC.md`).

use super::*;
use std::time::Duration;

/// L1. parse_hosts keeps exactly the `0.0.0.0 <domain>` entries and
/// ignores comments, blanks and other addresses.
#[test]
fn l1_parse_hosts() {
    let body = "# comment\n\n127.0.0.1 localhost\n0.0.0.0 ads.example.com\n\
                0.0.0.0\ttracker.example.net # trailing comment\n  0.0.0.0   x.test  \n";
    let got = parse_hosts(body);
    let want: HashSet<String> = ["ads.example.com", "tracker.example.net", "x.test"]
        .map(String::from)
        .into();
    assert_eq!(got, want);
}

/// L2. Matching respects DNS name equivalence: names that differ only in
/// ASCII case are the same name (RFC 1035 §2.3.3, RFC 4343), so
/// contains(n) = contains(lowercase(n)).
///
/// Regression for #8: covers mixed-case queries, including DNS 0x20
/// randomized spellings, and mixed-case entries in the hosts file.
#[test]
fn l2_matching_ignores_case() {
    let bl = DNSBlocklist::new();
    bl.replace(parse_hosts(
        "0.0.0.0 ads.example.com\n0.0.0.0 Tracker.Example.NET\n",
    ));
    assert!(bl.contains("tracker.example.net"));
    assert!(bl.contains("ads.example.com"));
    for spelling in ["ADS.EXAMPLE.COM", "Ads.Example.Com", "aDs.eXaMpLe.cOm"] {
        assert!(bl.contains(spelling), "{spelling} not blocked");
    }
}

/// L5. A listed name also blocks every name under it: contains(n) holds
/// if n or any of its parents is listed. A name that merely ends in the
/// same characters (notexample.com) is not under it, and a parent of a
/// listed name (com) is not blocked.
#[test]
fn l5_matching_checks_subdomain() {
    let bl = DNSBlocklist::new();
    bl.replace(parse_hosts(
        "0.0.0.0 example.com\n0.0.0.0 Tracker.Example.NET\n",
    ));
    assert!(bl.contains("ads.example.com"));
    assert!(!bl.contains("example.ads.com"));
    assert!(bl.contains("x.y.example.com"));
    assert!(bl.contains("Pixel.TRACKER.example.net"));
    assert!(!bl.contains("notexample.com"));
    assert!(!bl.contains("com"));
}

#[path = "http_fixture.rs"]
mod http_fixture;
use http_fixture::{Reply, refused_url, send, serve};

const LIST: &str = "# StevenBlack-style hosts file\n127.0.0.1 localhost\n\
                    0.0.0.0 ads.example.com\n0.0.0.0 Tracker.Example.NET\n";

/// L3. `download` returns the (lowercased) domains of a list served with
/// a 2xx status.
#[tokio::test]
async fn l3_download_loads_the_list() {
    let url = serve(send(200, LIST)).await;
    let got = download(&url, Duration::from_secs(5)).await.unwrap();
    let want: HashSet<String> = ["ads.example.com", "tracker.example.net"]
        .map(String::from)
        .into();
    assert_eq!(got, want);
}

/// L4. `download` fails, rather than returning an empty or partial list,
/// on an HTTP error status, a body with no entries, a refused connection,
/// or no answer within the timeout.
#[tokio::test]
async fn l4_download_failures() {
    let timeout = Duration::from_secs(5);

    for status in [404, 500, 503] {
        let url = serve(send(status, LIST)).await;
        match download(&url, timeout).await {
            Err(DownloadError::Status(s)) => assert_eq!(s.as_u16(), status),
            other => panic!("HTTP {status}: {other:?}"),
        }
    }

    // An error or captive portal page served with 200, and an empty body.
    for body in ["<html><body>Rate limit exceeded</body></html>", ""] {
        let url = serve(send(200, body)).await;
        match download(&url, timeout).await {
            Err(e @ DownloadError::NoEntries { .. }) => {
                assert!(
                    e.to_string().contains("no `0.0.0.0 <domain>` entries"),
                    "{e}"
                )
            }
            other => panic!("{body:?}: {other:?}"),
        }
    }

    match download(&refused_url(), timeout).await {
        Err(e @ DownloadError::Request(_)) => {
            // The reason from the source chain is in the message.
            assert!(e.to_string().to_lowercase().contains("refused"), "{e}")
        }
        other => panic!("refused: {other:?}"),
    }

    let url = serve(Reply::Stall).await;
    let start = std::time::Instant::now();
    match download(&url, Duration::from_millis(300)).await {
        Err(DownloadError::TimedOut(after)) => assert_eq!(after, Duration::from_millis(300)),
        other => panic!("stall: {other:?}"),
    }
    assert!(
        start.elapsed() < Duration::from_secs(3),
        "{:?}",
        start.elapsed()
    );

    // A body that stops halfway also times out: the timeout covers the
    // whole download, not just the headers.
    let url = serve(Reply::HalfBody(LIST.into())).await;
    assert!(matches!(
        download(&url, Duration::from_millis(300)).await,
        Err(DownloadError::TimedOut(_))
    ));
}
