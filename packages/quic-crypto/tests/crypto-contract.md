# quic-crypto behavior register

Public behavior of the `quic-crypto` package raw primitives, the package build and manifest
boundary, and the FFI-free root `Quic` package with the adapter package present.

### HKDF1

- **Actor**: package consumer importing `QuicCrypto` through the `quic-crypto-check`
  executable group `contract/hkdf1`.
- **Boundary**: public `QuicCrypto.hkdfExtract`, `QuicCrypto.hkdfExpand`, and
  `QuicCrypto.hkdfExpandLabel` over `Quic.Bytes`; observed through the executable exit status
  and the `ok   contract/hkdf1 (` output line.
- **Observable outcome**: exact full `Except Quic.CryptoError Bytes` results with exact bytes:
  RFC 5869 cases 1–3 (`hkdfExtract` and `hkdfExpand`, including empty salt and empty info);
  RFC 9001 Appendix A.1 initial secret and client/server secrets, keys, IVs, and header
  protection keys; RFC 9001 Appendix A.5 key, IV, header protection key, and `ku`; the RFC
  8446 labeled-expansion encoding relation where `hkdfExpandLabel` and `hkdfExpand` on
  `00200f746c73313320636c69656e7420696e00` both return the A.1 client secret and on
  `00200d746c7331332071756963206b7500` both return the A.5 `ku`; and the limits paired with
  valid controls: length 0 returns `.ok []`, length 8160 succeeds with exact output length
  8160, length 8161 returns `.error .invalidOutputLength`, a 249-byte label with length 16
  succeeds with exact length 16, and a 250-byte label with length 16 returns
  `.error .invalidOutputLength`.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-crypto && lake build && out=$(lake exe quic-crypto-check) && printf "%s\n" "$out" && printf "%s\n" "$out" | grep -q "^ok   contract/hkdf1 "'
  ```

### AEAD1

- **Actor**: package consumer importing `QuicCrypto` through the `quic-crypto-check`
  executable group `contract/aead1`.
- **Boundary**: public `QuicCrypto.AeadAlgorithm` constructors `aes128Gcm`, `aes256Gcm`, and
  `chacha20Poly1305`, and `QuicCrypto.aeadSeal` and `QuicCrypto.aeadOpen` over `Quic.Bytes`
  with ciphertext followed by a 16-byte tag; observed through the executable exit status and
  the `ok   contract/aead1 (` output line.
- **Observable outcome**: exact full `Except Quic.CryptoError Bytes` results with exact bytes:
  NIST SP 800-38D AES-128-GCM tc1, tc2, and tc4; NIST AES-256-GCM tc13 and tc16; RFC 8439
  section 2.8.2 ChaCha20-Poly1305 full and empty-plaintext vectors; and RFC 9001 Appendix A.5
  sealing `01` with associated data `4200bff4` to `655e5cd55c41f69080575d7999c25a5bfb` and
  opening it back to `01`. For each algorithm, sealing a fixed non-empty fixture returns
  `.ok sealed`, `sealed.length = plaintext.length + 16`, and opening the same sealed bytes
  returns `.ok plaintext`. Each algorithm refuses key lengths `keyLen - 1` and `keyLen + 1`
  on seal and open with `.error .invalidKeyLength`, nonce lengths 11 and 13 with
  `.error .invalidIvLength`, and open with empty ciphertext, ciphertext truncated to 15
  bytes, a flipped last tag byte, a flipped first ciphertext byte, or altered associated data
  with `.error .authenticationFailed`, paired with valid seal/open controls before and after
  the refusals. The upstream `> INT_MAX` associated-data or plaintext length refusal is not
  driven because allocating over 2 GiB is infeasible.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-crypto && lake build && out=$(lake exe quic-crypto-check) && printf "%s\n" "$out" && printf "%s\n" "$out" | grep -q "^ok   contract/aead1 "'
  ```

### HP1

- **Actor**: package consumer importing `QuicCrypto` through the `quic-crypto-check`
  executable group `contract/hp1`.
- **Boundary**: public `QuicCrypto.aesEcbEncryptBlock` and `QuicCrypto.chacha20Block` over
  `Quic.Bytes`; observed through the executable exit status and the
  `ok   contract/hp1 (` output line.
- **Observable outcome**: exact full `Except Quic.CryptoError Bytes` results with exact bytes
  and lengths: FIPS-197 AES-128 C.1 and AES-256 C.3 blocks of length 16; RFC 9001 Appendix
  A.2 `aesEcbEncryptBlock` of the A.2 sample with the client header-protection key returns a
  16-byte block whose first 5 bytes are `437b9aec36`; the RFC 8439 section 2.3.2 ChaCha20
  block for counter 1 is the exact 64-byte block; and RFC 9001 Appendix A.5 derives counter
  `0x5cd55c5e` and nonce `41f69080575d7999c25a5bfb` from sample
  `5e5cd55c41f69080575d7999c25a5bfb`, producing a 64-byte block whose first 5 bytes are
  `aefefe7d03`. Key lengths 0, 15, 17, 31, and 33 are refused by `aesEcbEncryptBlock` with
  `.error .invalidKeyLength`; block lengths 0, 15, and 17 with a valid 16-byte key with
  `.error .invalidSampleLength`; ChaCha20 key lengths 0, 16, 31, and 33 with
  `.error .invalidKeyLength`; and nonce lengths 0, 11, and 13 with a valid 32-byte key with
  `.error .invalidIvLength`. Valid known-answer controls appear before and after the refusal
  cases in the same group.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-crypto && lake build && out=$(lake exe quic-crypto-check) && printf "%s\n" "$out" && printf "%s\n" "$out" | grep -q "^ok   contract/hp1 "'
  ```

### RNG1

- **Actor**: package consumer importing `QuicCrypto` through the `quic-crypto-check`
  executable effectful group `contract/rng1`.
- **Boundary**: public `QuicCrypto.randomBytes : Nat → IO (Except RandomError Bytes)` and
  `QuicCrypto.RandomError`; observed through the executable exit status and the
  `ok   contract/rng1 (` output line.
- **Observable outcome**: `randomBytes 0` returns exactly `.ok []`; `randomBytes 1` and
  `randomBytes 32` return `.ok bytes` of exact length 1 and 32; `randomBytes (2 ^ 31)`
  (`2147483648`, above `2^31 - 1`) returns `.error .invalidOutputLength` beside a valid
  32-byte control in the same group. Only zero-length content, positive-length shape, and the
  over-limit refusal are asserted; no content equality is asserted for random bytes. The
  `RandomError.entropyUnavailable` branch requires an OpenSSL entropy failure and is not
  deterministically triggerable, and the maximum valid length `2^31 - 1` is not allocated.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-crypto && lake build && out=$(lake exe quic-crypto-check) && printf "%s\n" "$out" && printf "%s\n" "$out" | grep -q "^ok   contract/rng1 "'
  ```

### PKG1

- **Actor**: repository verifier or gate running
  `bash packages/quic-crypto/tests/contract-package.sh` from the repository root.
- **Boundary**: the `packages/quic-crypto` Lake package directory, `lakefile.lean`,
  `lean-toolchain`, `lake-manifest.json`, and the `lake build` and
  `lake exe quic-crypto-check` executable boundary.
- **Observable outcome**: the script resolves the repository root from its own path, changes
  to that root, and exits nonzero on any mismatch: package files
  `packages/quic-crypto/{lakefile.lean,lean-toolchain,lake-manifest.json,QuicCrypto.lean}`
  exist; package and root `lean-toolchain` files are byte-identical and equal
  `leanprover/lean4:v4.35.0`; package `lakefile.lean` sets `fixedToolchain := true`, has the
  exact lines `require quic from "../.."` and
  `require «sc-crypto-ffi» from git "https://github.com/scidonia/sc-crypto-lean.git" @ "v0.2.0" / "packages/sc-crypto-ffi"`,
  and sets `moreLinkArgs := #["-lcrypto"]` inside the `lean_exe «quic-crypto-check»` block;
  `lake-manifest.json` is nonempty and contains exactly one top-level package object whose
  `"name"` is `"«sc-crypto-ffi»"`, and that same object records `"type": "git"`, `"url":
  "https://github.com/scidonia/sc-crypto-lean.git"`, `"subDir": "packages/sc-crypto-ffi"`,
  `"inputRev": "v0.2.0"`, and `"rev": "8541e02454cc9202f4bc681607d2ef726efc6662"`; and
  `nix develop "path:$ROOT" -c bash -c 'cd packages/quic-crypto && lake build && lake exe quic-crypto-check'`
  exits 0 with output containing a line starting `ok   ` and a line starting
  `all checks passed (`.
- **Focused command**:
  ```bash
  bash packages/quic-crypto/tests/contract-package.sh
  ```

### FFI1

- **Actor**: repository verifier or gate running
  `bash packages/quic-crypto/tests/contract-root-ffi-free.sh` from the repository root.
- **Boundary**: the combined root pure `Quic` package and coexisting
  `packages/quic-crypto` FFI adapter package; observed through file search, comparison of the
  root paths against base revision `d43648786d80dc439de1bab8f7471e6494efa739`, and root
  `lake build` and `lake exe quic-check` exit status.
- **Observable outcome**: the script resolves the repository root from its own path, changes
  to that root, and exits nonzero on any mismatch: the adapter package exists and
  `packages/quic-crypto/lakefile.lean` contains `sc-crypto-ffi` and
  `packages/quic-crypto/QuicCrypto.lean` contains `import ScCrypto`, so the check is
  non-vacuous; `grep -rnE '^import (ScCrypto|LeanIn|Std\.Async)|@\[extern' Quic lakefile.lean`
  produces no matches (exit 1), and `grep -nE '^require|sc-crypto-ffi|quic-crypto' lakefile.lean`
  produces no matches; affirmative controls in the same run find `structure CryptoPrimitives`
  at `Quic/Crypto.lean:70`, find `import ScCrypto` in `packages/quic-crypto/QuicCrypto.lean`
  with the same import alternation, find `sc-crypto-ffi` in
  `packages/quic-crypto/lakefile.lean`, and match `@[extern "probe"]` in a temporary file
  created under `mktemp -d` and removed on exit; `git diff --exit-code d43648786d80dc439de1bab8f7471e6494efa739 -- Quic lakefile.lean tests`
  exits 0 and `git status --porcelain -- Quic lakefile.lean tests` is empty; and
  `nix develop "path:$ROOT" -c bash -c 'lake build && lake exe quic-check'` exits 0.
- **Focused command**:
  ```bash
  bash packages/quic-crypto/tests/contract-root-ffi-free.sh
  ```
