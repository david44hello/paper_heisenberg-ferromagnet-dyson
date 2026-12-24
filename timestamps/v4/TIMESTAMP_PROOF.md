# Cryptographic Timestamp Proof — paper_heisenberg-ferromagnet-dyson (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_heisenberg-ferromagnet-dyson (v4)`
- **Proof Package Generated:** `2026-12-24 17:18:49 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `abc78b8381405d4f312266fa80e49aeb62cc8cd8d8bfa0534833bccc2760008b`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 17:18:43 UTC** (signed by DigiCert, serial `0x8ECB4526083637D5C9F28599EE6CA28D`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 17:18 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `heisenberg_ferromagnet_dyson_v4.pdf` | 1,674,801 | `d3d3d994009a4d027e823c0ca2739f6973d22b145d3ecfd4a9a924819d4258ba` |
| `heisenberg_ferromagnet_dyson_v4.tex` | 306,337 | `0e722b5278d800519729969c9727a236883c8ec81a7d3f886d6265835473e68d` |
| `heisenberg_ferromagnet_dyson_v4_source.zip` | 1,913,563 | `a10f9d528a64fb5c763094637208e5bf10dca888ec2ee3d8ee129619c5670165` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `abc78b8381405d4f312266fa80e49aeb62cc8cd8d8bfa0534833bccc2760008b`) at **`2026-12-24 17:18:43 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `heisenberg_ferromagnet_dyson_v4.pdf.tsr` certifies `heisenberg_ferromagnet_dyson_v4.pdf` (SHA-256 `d3d3d994009a4d027e823c0ca2739f6973d22b145d3ecfd4a9a924819d4258ba`) at **`2026-12-24 17:18:43 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `abc78b8381405d4f312266fa80e49aeb62cc8cd8d8bfa0534833bccc2760008b`) — **Pending Bitcoin confirmation — submitted 2026-12-24 17:18 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `heisenberg_ferromagnet_dyson_v4.pdf.ots` certifies `heisenberg_ferromagnet_dyson_v4.pdf` (SHA-256 `d3d3d994009a4d027e823c0ca2739f6973d22b145d3ecfd4a9a924819d4258ba`) — **Pending Bitcoin confirmation — submitted 2026-12-24 17:18 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25607609
- **GitHub:** https://github.com/david44hello/paper_heisenberg-ferromagnet-dyson/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25607609`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_heisenberg-ferromagnet-dyson/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_heisenberg-ferromagnet-dyson`): `unavailable` (Best-effort ping did not complete within 6s (URLError: <urlopen error _ssl.c:984: The handshake operation timed out>))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `heisenberg_ferromagnet_dyson_v4.pdf` and `heisenberg_ferromagnet_dyson_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
