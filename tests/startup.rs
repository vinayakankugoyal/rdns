//! Startup, end to end (see `docs/SPEC.md`, S1 and S2): the real binary,
//! a loopback HTTP server for the blocklist and a loopback DNS client.

#[path = "../src/spec/http_fixture.rs"]
mod http_fixture;

use http_fixture::{Reply, refused_url, send, serve};
use std::process::Stdio;
use std::time::{Duration, Instant};
use tokio::process::{Child, Command};

/// Starts rdns on a free loopback port with the blocklist at `url`. The
/// upstream is a closed port: these tests only ask about blocked names.
fn rdns(url: &str) -> (Child, u16) {
    let port = std::net::UdpSocket::bind("127.0.0.1:0")
        .unwrap()
        .local_addr()
        .unwrap()
        .port();
    let child = Command::new(env!("CARGO_BIN_EXE_rdns"))
        .args([
            "--no-tui",
            "--resolver",
            "127.0.0.1:9",
            "--blocklist-url",
            url,
        ])
        .args(["--port", &port.to_string()])
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .kill_on_drop(true)
        .spawn()
        .unwrap();
    (child, port)
}

/// An A query for `name` with ID 0x1234.
fn query(name: &str) -> Vec<u8> {
    let mut q = vec![0x12, 0x34, 0x01, 0x00, 0, 1, 0, 0, 0, 0, 0, 0];
    for label in name.split('.') {
        q.push(label.len() as u8);
        q.extend_from_slice(label.as_bytes());
    }
    q.extend([0, 0, 1, 0, 1]);
    q
}

#[derive(Debug, PartialEq)]
enum Asked {
    Answer(Vec<u8>),
    /// Nothing is listening: the kernel sent ICMP port unreachable.
    Refused,
    /// No reply within the wait.
    Silent,
}

/// Asks rdns on `port` for `name`. A blocking std socket, on a blocking
/// thread, because it reports the ICMP refusal as ECONNREFUSED from
/// `recv`, which tokio's socket doesn't surface.
async fn ask(port: u16, name: &str, wait: Duration) -> Asked {
    let q = query(name);
    tokio::task::spawn_blocking(move || {
        let socket = std::net::UdpSocket::bind("127.0.0.1:0").unwrap();
        socket.connect(("127.0.0.1", port)).unwrap();
        socket.set_read_timeout(Some(wait)).unwrap();
        if socket.send(&q).is_err() {
            return Asked::Refused;
        }
        let mut buf = [0; 512];
        match socket.recv(&mut buf) {
            Ok(n) => Asked::Answer(buf[..n].to_vec()),
            Err(e) if e.kind() == std::io::ErrorKind::ConnectionRefused => Asked::Refused,
            Err(e)
                if matches!(
                    e.kind(),
                    std::io::ErrorKind::WouldBlock | std::io::ErrorKind::TimedOut
                ) =>
            {
                Asked::Silent
            }
            Err(e) => panic!("recv: {e}"),
        }
    })
    .await
    .unwrap()
}

/// S1. If the blocklist can't be downloaded (HTTP error, no entries,
/// connection refused), rdns exits non-zero and says why on stderr.
#[tokio::test]
async fn s1_exits_without_a_blocklist() {
    let cases = [
        (
            serve(send(404, "0.0.0.0 ads.example.com\n")).await,
            "HTTP 404",
        ),
        (
            serve(send(200, "<html>Service Unavailable</html>")).await,
            "no `0.0.0.0 <domain>` entries",
        ),
        (refused_url(), "refused"),
    ];
    for (url, reason) in cases {
        let (child, _) = rdns(&url);
        let out = tokio::time::timeout(Duration::from_secs(30), child.wait_with_output())
            .await
            .expect("rdns kept running without a blocklist")
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{url}: {stderr}");
        assert!(stderr.contains("not starting"), "{url}: {stderr}");
        assert!(
            stderr.to_lowercase().contains(&reason.to_lowercase()),
            "{url}: expected {reason:?} in {stderr}"
        );
    }
}

/// S2. rdns answers no DNS query until the blocklist has loaded: its port
/// isn't even open, so a client is refused rather than left waiting. Once
/// the list is in, blocked names get 0.0.0.0.
#[tokio::test]
async fn s2_answers_only_after_the_list_loads() {
    let list_delay = Duration::from_secs(2);
    let url = serve(Reply::Send {
        status: 200,
        body: "0.0.0.0 blocked.test\n".into(),
        delay: list_delay,
    })
    .await;
    let start = Instant::now();
    let (mut child, port) = rdns(&url);

    tokio::time::sleep(Duration::from_millis(500)).await;
    assert_eq!(
        ask(port, "blocked.test", Duration::from_millis(500)).await,
        Asked::Refused
    );
    assert!(
        start.elapsed() < list_delay,
        "the check ran too late to mean anything"
    );

    let reply = loop {
        if let Asked::Answer(r) = ask(port, "blocked.test", Duration::from_millis(200)).await {
            break r;
        }
        if let Ok(Some(status)) = child.try_wait() {
            panic!("rdns exited: {status}");
        }
        assert!(
            start.elapsed() < Duration::from_secs(20),
            "rdns never answered"
        );
        tokio::time::sleep(Duration::from_millis(100)).await;
    };
    assert!(start.elapsed() >= list_delay);
    assert_eq!(&reply[..2], &[0x12, 0x34], "ID");
    assert_eq!(reply[3] & 0x0f, 0, "RCODE");
    assert_eq!(&reply[6..8], &[0, 1], "ANCOUNT");
    assert_eq!(&reply[reply.len() - 4..], &[0, 0, 0, 0], "A 0.0.0.0");
}
