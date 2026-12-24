# Cryptographic Timestamp Proof — paper_heisenberg-ferromagnet-dyson (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_heisenberg-ferromagnet-dyson (v3)`
- **Proof Package Generated:** `2026-12-24 03:54:24 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `23bd573b62101217bf500f811550850a3b140bec0becd75bed497176e0057210`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 03:54:18 UTC** (signed by DigiCert, serial `0x665998525B84DE3DA88AAD1C2BB56295`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 03:54 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `heisenberg_ferromagnet_dyson_v3.pdf` | 1,047,979 | `c4aff9111c55d321418a0f5db7ae477da41d47a23401b3c588e00e2e033ce51b` |
| `heisenberg_ferromagnet_dyson_v3.tex` | 272,656 | `fdf15bc6e2bc63e74c9adc372fcd5e88ae225e5d1b8b4ec42b21e04f78d2fb92` |
| `heisenberg_ferromagnet_dyson_v3_source.zip` | 181,090 | `8de324180a9e47863f6a56f34aa5b1acabdf0c9142dec5c31a8cde419093c68e` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `23bd573b62101217bf500f811550850a3b140bec0becd75bed497176e0057210`) at **`2026-12-24 03:54:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `heisenberg_ferromagnet_dyson_v3.pdf.tsr` certifies `heisenberg_ferromagnet_dyson_v3.pdf` (SHA-256 `c4aff9111c55d321418a0f5db7ae477da41d47a23401b3c588e00e2e033ce51b`) at **`2026-12-24 03:54:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `23bd573b62101217bf500f811550850a3b140bec0becd75bed497176e0057210`) — **Pending Bitcoin confirmation — submitted 2026-12-24 03:54 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `heisenberg_ferromagnet_dyson_v3.pdf.ots` certifies `heisenberg_ferromagnet_dyson_v3.pdf` (SHA-256 `c4aff9111c55d321418a0f5db7ae477da41d47a23401b3c588e00e2e033ce51b`) — **Pending Bitcoin confirmation — submitted 2026-12-24 03:54 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25579796
- **GitHub:** https://github.com/david44hello/paper_heisenberg-ferromagnet-dyson/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25579796`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_heisenberg-ferromagnet-dyson/tree/v3`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_heisenberg-ferromagnet-dyson`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_heisenberg-ferromagnet-dyson (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `heisenberg_ferromagnet_dyson_v3.pdf` and `heisenberg_ferromagnet_dyson_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
