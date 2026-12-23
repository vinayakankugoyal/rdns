//! A one-route HTTP server on loopback, for the blocklist download tests
//! (`blocklist_spec.rs` and `tests/startup.rs`).
#![allow(dead_code)]

use std::net::SocketAddr;
use std::time::Duration;
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::TcpListener;

/// What the server does with every request.
#[derive(Clone)]
pub enum Reply {
    /// Waits `delay`, then answers with `status` and `body`.
    Send {
        status: u16,
        body: String,
        delay: Duration,
    },
    /// Reads the request and never answers.
    Stall,
    /// Sends the headers and half of `body`, then stops.
    HalfBody(String),
}

/// Answers at once with `status` and `body`.
pub fn send(status: u16, body: &str) -> Reply {
    Reply::Send {
        status,
        body: body.to_string(),
        delay: Duration::ZERO,
    }
}

/// Starts the server and returns the URL it serves.
pub async fn serve(reply: Reply) -> String {
    let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
    let addr = listener.local_addr().unwrap();
    tokio::spawn(async move {
        while let Ok((mut conn, _)) = listener.accept().await {
            let reply = reply.clone();
            tokio::spawn(async move {
                let mut request = Vec::new();
                let mut buf = [0; 1024];
                while !request.windows(4).any(|w| w == b"\r\n\r\n") {
                    match conn.read(&mut buf).await {
                        Ok(0) | Err(_) => return,
                        Ok(n) => request.extend_from_slice(&buf[..n]),
                    }
                }
                match reply {
                    Reply::Stall => std::future::pending::<()>().await,
                    Reply::HalfBody(body) => {
                        let head = format!(
                            "HTTP/1.1 200 Test\r\ncontent-length: {}\r\n\r\n",
                            body.len()
                        );
                        let _ = conn.write_all(head.as_bytes()).await;
                        let _ = conn.write_all(&body.as_bytes()[..body.len() / 2]).await;
                        std::future::pending::<()>().await
                    }
                    Reply::Send {
                        status,
                        body,
                        delay,
                    } => {
                        tokio::time::sleep(delay).await;
                        let head = format!(
                            "HTTP/1.1 {status} Test\r\ncontent-type: text/plain\r\n\
                             content-length: {}\r\nconnection: close\r\n\r\n",
                            body.len()
                        );
                        let _ = conn.write_all(head.as_bytes()).await;
                        let _ = conn.write_all(body.as_bytes()).await;
                        let _ = conn.shutdown().await;
                    }
                }
            });
        }
    });
    format!("http://{addr}/hosts")
}

/// A URL on loopback where nothing is listening, so connecting is refused.
pub fn refused_url() -> String {
    let addr: SocketAddr = std::net::TcpListener::bind("127.0.0.1:0")
        .unwrap()
        .local_addr()
        .unwrap();
    format!("http://{addr}/hosts")
}
