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
  `lake exe quic-crypto-check` executable boundary, built in a fresh temporary copy of the
  worktree (`.git` and `.lake` excluded at every depth) against the exact pinned
  `sc-crypto-ffi` v0.2.0 source provisioned deterministically offline from the tracked
  fixture bundle `packages/quic-crypto/tests/fixtures/sc-crypto-lean-v0.2.0.bundle`; no
  remote fetch is possible.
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
  `"inputRev": "v0.2.0"`, and `"rev": "8541e02454cc9202f4bc681607d2ef726efc6662"`; the
  fixture bundle exists and is non-empty; `git bundle verify` passes and its
  `refs/tags/v0.2.0` peels to `8541e02454cc9202f4bc681607d2ef726efc6662`; a temporary local
  bare repository materialized from the bundle has `refs/heads/main` at that commit and
  `HEAD` symbolic to `refs/heads/main`; a fresh temporary copy of the current worktree bytes
  excludes `.git` and `.lake` at every depth and is verified identical to the worktree files
  (so untracked fixture and script are copied) with none of `.git` or `.lake` present; the
  temporary directory is removed on exit; under `GIT_CONFIG_COUNT=1`,
  `GIT_CONFIG_KEY_0="url.file://<bare>.insteadOf"`,
  `GIT_CONFIG_VALUE_0="https://github.com/scidonia/sc-crypto-lean.git"`,
  `GIT_CONFIG_GLOBAL=/dev/null`, `GIT_CONFIG_NOSYSTEM=1`, `GIT_ALLOW_PROTOCOL=file`, and
  `GIT_TERMINAL_PROMPT=0`, the positive control
  `git ls-remote https://github.com/scidonia/sc-crypto-lean.git refs/heads/main` resolves to
  `8541e02454cc9202f4bc681607d2ef726efc6662` via the file rewrite and the negative control
  `git ls-remote https://example.invalid/sc-crypto-lean.git refs/heads/main` fails without
  network; `nix develop --offline "path:$TREE" -c bash -c 'cd packages/quic-crypto && lake build && lake exe quic-crypto-check'`
  runs from the fresh copy under that environment, exits 0, and its output contains a line
  starting `ok   ` and a line starting `all checks passed (`; and the fresh copy's own
  materialized dependency checkout at `packages/quic-crypto/.lake/packages/sc-crypto-ffi` is
  at rev `8541e02454cc9202f4bc681607d2ef726efc6662`. No warmed `.lake` directory is used or
  accepted, the committed `lakefile.lean` require lines, `lake-manifest.json` pin, and
  `quic-crypto-check` gate behavior are unchanged, no scenario constructs a mock for a
  network service, clock, or LLM, and no fixture calls a remote service directly (the bundle
  is an offline source fixture for the exact pinned dependency).
- **Focused command**:
  ```bash
  bash packages/quic-crypto/tests/contract-package.sh
  ```

### FFI1

- **Actor**: repository verifier or gate running
  `bash packages/quic-crypto/tests/contract-root-ffi-free.sh` from the repository root.
- **Boundary**: the combined root pure `Quic` package and coexisting
  `packages/quic-crypto` FFI adapter package; observed through file search, root `lakefile.lean`
  content assertions, required RT root path and registry assertions, an approved-path drift
  check over `Quic/` and `tests/` against base revision
  `d43648786d80dc439de1bab8f7471e6494efa739` with a same-run control exercising the complete
  tracked+untracked inventory/filter path on temporary git repositories (tracked, untracked,
  and approved-inventory controls), and root `lake build` and `lake exe quic-check`
  exit status.
- **Observable outcome**: the script resolves the repository root from its own path, changes
  to that root, and exits nonzero on any mismatch: the adapter package exists and
  `packages/quic-crypto/lakefile.lean` contains `sc-crypto-ffi` and
  `packages/quic-crypto/QuicCrypto.lean` contains `import ScCrypto`, so the check is
  non-vacuous; `grep -rnE '^import (ScCrypto|LeanIn|Std\.Async|Tls(\.|$))|@\[extern' Quic tests lakefile.lean`
  produces no matches (exit 1), and `grep -nE '^require|sc-crypto-ffi|quic-crypto' lakefile.lean`
  produces no matches; affirmative controls in the same run find `structure CryptoPrimitives`
  at `Quic/Crypto.lean:70`, find `import ScCrypto` in `packages/quic-crypto/QuicCrypto.lean`
  with the same import alternation, find `sc-crypto-ffi` in
  `packages/quic-crypto/lakefile.lean`, and match `@[extern "probe"]` in a temporary file
  created under `mktemp -d` and removed on exit; root `lakefile.lean` names
  `packages/leanin-quic`, its `packages/<name>` path-token census yields only
  `packages/leanin-quic` while the same detector reports `packages/probe-pkg` in a temporary
  probe file removed on exit, and `lakefile.lean` still declares `package quic where`,
  `version := v!"0.1.0"`,
  `description := "A pure, FFI-free QUIC protocol core for Lean 4; the LeanIn carrier is the separate package leanin-quic."`,
  `keywords := #["quic", "transport", "leanin"]`,
  `license := "Apache-2.0"`, `licenseFiles := #["LICENSE", "NOTICE"]`,
  `fixedToolchain := true`, `lean_lib Quic`, `lean_lib QuicCheckSupport`, `lean_exe
  «quic-check» where`, `globs := #[.andSubmodules \`Quic]`, `globs := #[.submodules \`QuicCheck]`,
  `root := \`QuicCheck`, `srcDir := "tests"`, `supportInterpreter := true`, and
  `extraDepTargets := #[\`QuicCheckSupport]`; required RT root paths
  `Quic/Connection/Engine/Retry.lean`, `tests/QuicCheck/Vectors/ConnectionEngine/Retry.lean`,
  and `tests/QuicCheck/Contracts/ConnectionEngine/Retry.lean` exist as files while
  `tests/QuicCheck/Vectors/ConnectionEngine.lean` imports or names
  `QuicCheck.Vectors.ConnectionEngine.Retry` and
  `tests/QuicCheck/Contracts/ConnectionEngine.lean` imports or names
  `QuicCheck.Contracts.ConnectionEngine.Retry`; the approved-path drift check collects
  `git diff --name-only d43648786d80dc439de1bab8f7471e6494efa739 -- Quic tests` and
  `git ls-files --others --exclude-standard -- Quic tests` and exits nonzero when any reported
  path fails the approved root-path shell case globs `Quic/Connection/Engine.lean`,
  `Quic/Connection/Engine/*`, `Quic/Error.lean`, `Quic/Proof/*`, `tests/QuicCheck/Vectors.lean`,
  `tests/QuicCheck/Contracts.lean`, `tests/QuicCheck/Vectors/*`, and
  `tests/QuicCheck/Contracts/*`, while an affirmative control in the same run accepts
  `Quic/Connection/Engine/Retry.lean` and rejects `Quic/Packet.lean` on probe path strings; the
  same-run inventory control exercises the complete tracked+untracked inventory/filter path
  through that shared drift function on temporary git repositories, with a tracked control
  staging `Quic/Packet.lean` that must be reported as drift, an untracked control leaving
  `Quic/Stray.lean` untracked that must be reported as drift, and an approved-inventory control
  staging `Quic/Connection/Engine/Retry.lean` that must report no violation; and
  `nix develop "path:$ROOT" -c bash -c 'lake build && lake exe quic-check'` exits 0.
- **Focused command**:
  ```bash
  bash packages/quic-crypto/tests/contract-root-ffi-free.sh
  ```

### ADAPT1

- **Actor**: package consumer importing `QuicCrypto` and root `Quic` through the
  `quic-crypto-check` executable group `contract/adapt1`.
- **Boundary**: public `QuicCrypto.primitives : Quic.CryptoPrimitives`, consumed by
  `Quic.Keys` (`initialSecret`, `initialDirectionSecret`, `deriveInitialKeys`,
  `derivePacketKeys`, `updateKeys`) and `Quic.Protection` (`headerProtectionSample`,
  `computeHeaderMask`, `applyHeaderMask`, `removeHeaderMask`, `applyHeaderProtection`,
  `removeHeaderProtection`, `makeNonce`, `sealPayload`, `openPayload`) over `Quic.Bytes`;
  observed through the executable exit status and the `ok   contract/adapt1 (` output line.
- **Observable outcome**: exact full parsed equality with exact bytes and all five
  `PacketKeys` fields (`algorithm`, `secret`, `key`, `iv`, `hpKey`). RFC 9001 Appendix A.1
  with DCID `8394c8f03e515708` and `Quic.Keys.initialSalt`: `primitives.hkdfExtract` returns
  `.ok 7db5df06e7a69e432496adedb00851923595221596ae2ae9fb8115c1e9ed0a44`;
  `initialDirectionSecret` returns `.ok c00cf151ca5be075ed0ebfb5c80323c42d6b7db67881289af4008f1f6c357aea`
  for `.client` and
  `.ok 3c199828fd139efd216c155ad844cc81fb82fa8d7446fa7d78be803acdda951b` for `.server`;
  `deriveInitialKeys` returns
  `.ok ⟨.aes128Gcm, c00cf151ca5be075ed0ebfb5c80323c42d6b7db67881289af4008f1f6c357aea, 1f369613dd76d5467730efcbe3b1a22d, fa044b2f42a3fd3b46fb255c, 9f50449e04a0e810283a1e9933adedd2⟩`
  for `.client` and
  `.ok ⟨.aes128Gcm, 3c199828fd139efd216c155ad844cc81fb82fa8d7446fa7d78be803acdda951b, cf3a5331653c364c88f0f379b6067e37, 0ac1493ca1905853b0bba03e, c206b8d9b9f0f37644430b490eeaa314⟩`
  for `.server`. RFC 9001 Appendix A.2 with unprotected header
  `c300000001088394c8f03e5157080000449e00000002`, sample
  `d1b1c98dd7689fb8ec11d242b123dc9b`, and protected header
  `c000000001088394c8f03e5157080000449e7b9aec34`: `headerProtectionSample 18` of the
  protected packet returns `.ok d1b1c98dd7689fb8ec11d242b123dc9b`;
  `computeHeaderMask` returns `.ok 437b9aec36`; `applyHeaderMask 18` returns
  `.ok c000000001088394c8f03e5157080000449e7b9aec34`; `removeHeaderMask 18` returns
  `.ok c300000001088394c8f03e5157080000449e00000002`; `applyHeaderProtection` returns the
  protected packet and `removeHeaderProtection` returns the unprotected packet; and the
  round-trip `applyHeaderProtection` then `removeHeaderProtection` returns `.ok` of the
  original unprotected packet. RFC 9001 Appendix A.5 with secret
  `9ac312a7f877468ebe69422748ad00a15443f18203a07d6060f688f30f21632b`, associated data
  `4200bff4`, plaintext `01`, ciphertext `655e5cd55c41f69080575d7999c25a5bfb`, sample
  `5e5cd55c41f69080575d7999c25a5bfb`, unprotected packet
  `4200bff4655e5cd55c41f69080575d7999c25a5bfb`, and protected packet
  `4cfe4189655e5cd55c41f69080575d7999c25a5bfb`: `derivePacketKeys` returns
  `.ok ⟨.chacha20Poly1305, 9ac312a7f877468ebe69422748ad00a15443f18203a07d6060f688f30f21632b, c6d98ff3441c3fe1b2182094f69caa2ed4b716b65488960a7a984979fb23e1c8, e0459b3474bdd0e44a41c144, 25a282b9e82f06f21f488917a4fc8f1b73573685608597d0efcb076b0ab7a7a4⟩`;
  `makeNonce a5Iv 654360564` returns `.ok e0459b3474bdd0e46d417eb0`; `sealPayload` returns
  `.ok 655e5cd55c41f69080575d7999c25a5bfb` and `openPayload` returns `.ok 01`;
  `updateKeys` returns
  `.ok ⟨.chacha20Poly1305, 1223504755036d556342ee9361d253421a826c9ecdf3c7148684b36b714881f9, 777ec1a510f50ec05d08d554ea5ef34a42c12200bb0f5a59c95908c9cd9189d2, 4159d18afd0156a1e564d16c, 25a282b9e82f06f21f488917a4fc8f1b73573685608597d0efcb076b0ab7a7a4⟩`
  with the header-protection key and algorithm unchanged; `computeHeaderMask` returns
  `.ok aefefe7d03`; `applyHeaderMask 1` returns `.ok` of the protected packet and
  `removeHeaderMask 1` returns `.ok` of the unprotected packet; `applyHeaderProtection`
  returns `.ok` of the protected packet and `removeHeaderProtection` returns `.ok` of the
  unprotected packet.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-crypto && lake build && out=$(lake exe quic-crypto-check) && printf "%s\n" "$out" && printf "%s\n" "$out" | grep -q "^ok   contract/adapt1 "'
  ```

### ADAPT2

- **Actor**: package consumer importing `QuicCrypto` and root `Quic` through the
  `quic-crypto-check` executable group `contract/adapt2`.
- **Boundary**: `QuicCrypto.primitives` fields (`headerMask`, `aeadSeal`, `aeadOpen`,
  `hkdfExpandLabel`) directly and through `Quic.Keys` and `Quic.Protection`; observed through
  the executable exit status and the `ok   contract/adapt2 (` output line.
- **Observable outcome**: exact full `Except` equality with exact bytes, lengths, and error
  constructors, each refusal paired with valid controls before and after in the same group.
  Header mask: `prim.headerMask .aes128Gcm a1ClientHp a2Sample = .ok 437b9aec36` and
  `prim.headerMask .chacha20Poly1305 a5Hp a5Sample = .ok aefefe7d03`, each of length 5;
  `.aes128Gcm` hp key lengths 15 and 17 and `.chacha20Poly1305` hp key lengths 31 and 33
  return `.error .invalidHpKeyLength`; sample lengths 15 and 17 for both algorithms with a
  valid hp key return `.error .invalidSampleLength`; `.aes128Gcm` with both hp key length 15
  and sample length 15 returns `.error .invalidHpKeyLength` because key validation precedes
  sample validation; through `Quic.Protection`, `computeHeaderMask` and
  `applyHeaderProtection` on `{a5Keys with hpKey := a5Hp.take 31}` return
  `.error (.crypto .invalidHpKeyLength)` beside valid controls returning `.ok aefefe7d03`
  and `.ok` of the protected packet. Direct AEAD: `prim.aeadSeal` and `prim.aeadOpen`
  return `.ok 655e5cd55c41f69080575d7999c25a5bfb` and `.ok 01` for the Appendix A.5
  ChaCha20-Poly1305 vector; `prim.aeadSeal .aes128Gcm` with a 16-byte zero key, 12-byte zero
  nonce, empty associated data, and 16-byte zero plaintext returns `.ok 0388dace60b6a392f328c2b971b2fe78ab6e47d42cec13bdf53a67b21257bddf`,
  and `prim.aeadOpen` returns `.ok` of the 16 zero plaintext bytes; key lengths 31 and 33
  for ChaCha20-Poly1305 and 15 and 17 for AES-128-GCM on seal and open return
  `.error .invalidKeyLength`; nonce lengths 11 and 13 for both algorithms on seal and open
  return `.error .invalidIvLength`; and `.chacha20Poly1305` open with empty ciphertext,
  15-byte truncated ciphertext, flipped last tag byte, flipped first ciphertext byte, or
  altered associated data returns `.error .authenticationFailed`, as does `.aes128Gcm` open
  with 15-byte truncated ciphertext. Through `Quic.Protection`: `sealPayload` and
  `openPayload` return the Appendix A.5 `.ok` ciphertext and plaintext and complete an
  AES-128-GCM seal/open round-trip over 2-byte associated data and 3-byte plaintext whose
  open returns `.ok` of the sealed plaintext; AES key lengths 15 and 17 on seal and open and
  ChaCha20 key length 31 on seal return `.error .invalidKeyLength`; 11-byte AES and ChaCha20
  IVs on seal and open return `.error .invalidIvLength`; and open with 15-byte ciphertext,
  flipped tag byte, flipped ciphertext byte, or altered associated data returns
  `.error .authenticationFailed`. Adapter `hkdfExpandLabel` limits with
  `prk1 = 077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5`:
  `prim.hkdfExpandLabel prk1 "quic key" 0 = .ok []`;
  `prim.hkdfExpandLabel prk1 "quic key" 8160` is `.ok` with length 8160;
  `prim.hkdfExpandLabel prk1 "quic key" 8161` returns `.error .invalidOutputLength`;
  `prim.hkdfExpandLabel prk1 label249 16` (249 ASCII `a` bytes) is `.ok` with length 16;
  `prim.hkdfExpandLabel prk1 label250 16` (250 ASCII `a` bytes) returns
  `.error .invalidOutputLength`; and a valid `prim.hkdfExpandLabel prk1 "quic key" 16`
  control with length 16 follows the refusals. The adapter accepts only `aes128Gcm` and
  `chacha20Poly1305`; AES-256-GCM remains on the raw `AEAD1` surface, the upstream
  `> INT_MAX` length branch is not driven because allocating over 2 GiB is infeasible, and
  `RandomError.entropyUnavailable` is outside the adapter boundary.
- **Focused command**:
  ```bash
  nix develop "path:$PWD" -c bash -c 'cd packages/quic-crypto && lake build && out=$(lake exe quic-crypto-check) && printf "%s\n" "$out" && printf "%s\n" "$out" | grep -q "^ok   contract/adapt2 "'
  ```
