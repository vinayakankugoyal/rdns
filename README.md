# rDNS

Welcome to `rdns`, the artisanal, hand-crafted, free-range DNS resolver you never knew you needed. Because relying on your ISP's DNS is so 2005.

## What is this? 🤔

`rdns` is a blazing fast (mostly because it aggressively caches things) DNS forwarder written in Rust. It sits between you and the internet, quietly judging your requests and occasionally saying "Nope" if you try to visit something on the blocklist.

It's like a bouncer for your internet traffic, but written in Rust so it's *memory safe* while it rejects you.

## Features ✨

*   **Caching that actually works:** We remember where `google.com` is so you don't have to ask every 5 milliseconds. TTLs count down honestly, and NXDOMAIN stays NXDOMAIN.
*   **Encrypted upstream:** Cache misses go out over DNS-over-HTTPS, so your ISP can't read your lookups. It can still see which IPs you connect to, and your DNS provider sees everything, so pick one you like.
*   **Blocklisting:** We download a list of "bad" domains and pretend they don't exist. It's not censorship, it's *curated browsing*.
*   **Metrics:** We expose Prometheus metrics because if you can't graph your DNS latency, are you even an engineer?
*   **TUI (Terminal User Interface):** Look like a hacker from a 90s movie while monitoring your DNS traffic. Matrix rain not included (yet).
*   **Written in Rust:** So you can tell your friends you're running "blazingly fast" software.
*   **A written spec:** What rdns guarantees is [written down](docs/SPEC.md) and checked by the test suite. See below.

## Usage 🚀

1.  **Build it:**
    ```bash
    cargo build --release
    ```
    (Go grab a coffee, it's Rust, it compiles... eventually.)

2.  **Run it:**
    ```bash
    sudo ./target/release/rdns
    ```
    *Note: Sudo is needed because we bind to port 53 by default. We promise not to rm -rf / (unless you ask nicely).*

    **Advanced Options:**
    Want to listen on a non-privileged port or use a different upstream resolver? We got you.
    ```bash
    ./target/release/rdns --port 5353 --resolver https://9.9.9.9/dns-query
    ```
    The default is `https://1.1.1.1/dns-query`. The host must be an IP address, because rdns can't ask itself where its own DNS server is. If the resolver can't be reached you get SERVFAIL, never a quiet fallback to plaintext.

    Prefer plain old DNS that your ISP can read? Pass an address and port instead:
    ```bash
    ./target/release/rdns --resolver 8.8.8.8:53
    ```

    **Caching harder than the TTL says:**
    Keep cache entries for at least N seconds, even if a record's TTL is shorter. Records still count down to TTL 0, so your devices won't hang on to them any longer.
    ```bash
    ./target/release/rdns --min-cache-ttl 300
    ```

    **Headless Mode:**
    Don't need the fancy TUI? Run it in headless mode:
    ```bash
    sudo ./target/release/rdns --no-tui
    ```

    **No blocklist, no rdns:**
    rdns downloads its blocklist before it answers a single query. If the download fails (no network, an HTTP error, a timeout, or a page with no `0.0.0.0 <domain>` entries), it prints why to stderr and exits with status 1, so run it under something that restarts it, like systemd's `Restart=always`. A different list:
    ```bash
    sudo ./target/release/rdns --blocklist-url https://example.com/hosts
    ```

3.  **Point your DNS to it:**
    Change your computer's DNS settings to `127.0.0.1`.
    *Warning: If you break your internet, don't call us. We're probably debugging a borrow checker error.*

## The spec 📐

[`docs/SPEC.md`](docs/SPEC.md) defines what rdns promises. For example, the parser
finishes on *every* input, a reply only counts if it answers the question
that was actually asked, and a cached record never claims more TTL than it
has left. Each promise is a property checked by `cargo test`: exhaustively
where the inputs are small enough, otherwise with a fixed-seed generator.

Writing the spec found [eleven bugs](docs/SPEC.md#bugs-this-spec-found) in
rdns 0.1.0, among them a one-packet crash and a cache-poisoning weakness.
It's the reason they're fixed and the reason they stay fixed.

```bash
cargo test    # check every property
```

A [Lean 4 model](formal/README.md) of the codec and cache proves the parser
terminates on every input and only ever returns well-formed names, and
found [ten more bugs](docs/SPEC.md#bugs-the-lean-model-found), among them a
forged DNSSEC "authenticated" bit. All ten are fixed, and most of the
properties they broke are now proved.

```bash
cd formal && lake build    # check every proof (needs only the Lean toolchain)
```

## Nix ❄️

For those who have ascended beyond mere package managers, `rdns` is a flake.

*   **Run it without installing anything:**
    ```bash
    nix run github:vinayakankugoyal/rdns
    ```

*   **Install it:**
    ```bash
    nix profile install github:vinayakankugoyal/rdns
    ```

*   **Pin an official release:**
    ```bash
    nix run github:vinayakankugoyal/rdns/v0.1.0
    ```

*   **Hack on it:**
    ```bash
    nix develop   # cargo, rustc, rustfmt, clippy, rust-analyzer — all there
    ```

## Releases 📦

Official versions are cut by tagging. CI builds the flake for Linux
(x86_64/aarch64) and macOS (aarch64) and publishes the binaries as a GitHub
release.

1.  Bump `version` in `Cargo.toml` (and commit it).
2.  Tag and push:
    ```bash
    git tag v0.2.0
    git push origin v0.2.0
    ```
3.  That's it. The release workflow refuses to build if the tag doesn't
    match `Cargo.toml`, so you can't ship a version-number lie even if you
    try.

## The "I just want to see the pretty colors" Mode 🎨

Run the binary and marvel at the TUI. It shows logs, blocklist stats, and other things that make you feel like you're controlling the matrix.

![rDNS TUI](tui.png)

## Contributing 🤝

Found a bug? Want to add a feature? PRs are welcome! Just make sure `cargo fmt` doesn't yell at you.

## License 📜

This project is licensed under the **MIT License**. Because we believe in freedom, and also because we don't want to be liable for anything.