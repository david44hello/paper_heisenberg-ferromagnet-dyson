# Cryptographic Timestamp Proof — paper_heisenberg-ferromagnet-dyson (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_heisenberg-ferromagnet-dyson (v2)`
- **Proof Package Generated:** `2026-12-22 20:49:45 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `b69eb8101cd00f7b75968770addd6f9b651cca71ab6b9f7870aefddcd3fcca92`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 20:49:44 UTC** (signed by DigiCert, serial `0x0A4830BB9335A64AEAB38CAFE11165E5`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 20:49 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `heisenberg_ferromagnet_dyson_v2.pdf` | 1,048,701 | `20f1e532d7cb32e83b1284ee67ee0edf51c5e2127fea9380511c83f5271b1f03` |
| `heisenberg_ferromagnet_dyson_v2.tex` | 273,117 | `ebd970cd2ce20d36990f20053dab3848ac39fae1c6a1a331ff06ae29f2bd0a9f` |
| `heisenberg_ferromagnet_dyson_v2_source.zip` | 181,309 | `2e06148f47103c233b4abf8e17e3ffaa2230524db7db2428ad9beba6f31a1b81` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `b69eb8101cd00f7b75968770addd6f9b651cca71ab6b9f7870aefddcd3fcca92`) at **`2026-12-22 20:49:44 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `heisenberg_ferromagnet_dyson_v2.pdf.tsr` certifies `heisenberg_ferromagnet_dyson_v2.pdf` (SHA-256 `20f1e532d7cb32e83b1284ee67ee0edf51c5e2127fea9380511c83f5271b1f03`) at **`2026-12-22 20:49:44 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `b69eb8101cd00f7b75968770addd6f9b651cca71ab6b9f7870aefddcd3fcca92`) — **Pending Bitcoin confirmation — submitted 2026-12-22 20:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `heisenberg_ferromagnet_dyson_v2.pdf.ots` certifies `heisenberg_ferromagnet_dyson_v2.pdf` (SHA-256 `20f1e532d7cb32e83b1284ee67ee0edf51c5e2127fea9380511c83f5271b1f03`) — **Pending Bitcoin confirmation — submitted 2026-12-22 20:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25542514
- **GitHub:** https://github.com/david44hello/paper_heisenberg-ferromagnet-dyson/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25542514`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_heisenberg-ferromagnet-dyson/tree/v2`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_heisenberg-ferromagnet-dyson`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_heisenberg-ferromagnet-dyson (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `heisenberg_ferromagnet_dyson_v2.pdf` and `heisenberg_ferromagnet_dyson_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
