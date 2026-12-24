# Cryptographic Timestamp Proof — paper_megathrust-slip-gauge (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_megathrust-slip-gauge (v3)`
- **Proof Package Generated:** `2026-12-24 04:31:28 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `a7bee2bc4385e0c2d769f4010181d09719ce8c502281bb4a135b16d7a4c3aa47`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 04:31:22 UTC** (signed by DigiCert, serial `0x62EE38720294C2DCF3465185FDD63071`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 04:31 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `megathrust_slip_gauge_v3.pdf` | 663,130 | `76dbcbb72a9e5ebc75315bf58a97f8aefbec0aae662a6bf24cfba7124617345d` |
| `megathrust_slip_gauge_v3.tex` | 114,097 | `7834f3482602abd19f7fcb11d284754531abcabab0b6fc77741f4ec64ec78f69` |
| `megathrust_slip_gauge_v3_source.zip` | 35,129 | `28a1563b0c11b69fedbe6b900ebcb84ab955f5ba95b5d731a1d0f6233f3a23e1` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `a7bee2bc4385e0c2d769f4010181d09719ce8c502281bb4a135b16d7a4c3aa47`) at **`2026-12-24 04:31:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `megathrust_slip_gauge_v3.pdf.tsr` certifies `megathrust_slip_gauge_v3.pdf` (SHA-256 `76dbcbb72a9e5ebc75315bf58a97f8aefbec0aae662a6bf24cfba7124617345d`) at **`2026-12-24 04:31:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `a7bee2bc4385e0c2d769f4010181d09719ce8c502281bb4a135b16d7a4c3aa47`) — **Pending Bitcoin confirmation — submitted 2026-12-24 04:31 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `megathrust_slip_gauge_v3.pdf.ots` certifies `megathrust_slip_gauge_v3.pdf` (SHA-256 `76dbcbb72a9e5ebc75315bf58a97f8aefbec0aae662a6bf24cfba7124617345d`) — **Pending Bitcoin confirmation — submitted 2026-12-24 04:31 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25548863
- **GitHub:** https://github.com/david44hello/paper_megathrust-slip-gauge/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25548863`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_megathrust-slip-gauge/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_megathrust-slip-gauge`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_megathrust-slip-gauge (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `megathrust_slip_gauge_v3.pdf` and `megathrust_slip_gauge_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
