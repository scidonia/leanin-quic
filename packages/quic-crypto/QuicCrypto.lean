import Quic
import ScCrypto

/-!
# OpenSSL-backed crypto primitives for QUIC packet protection

`QuicCrypto` exposes the packet-protection primitives the QUIC core accepts as
`Quic.CryptoPrimitives`, plus the low-level header-protection blocks and OS random bytes the
pure `Quic` interface does not carry. Every operation validates its inputs and returns a typed
`Quic.CryptoError` (or `RandomError` for OS randomness); no error carries key, nonce, or
message bytes.

The HKDF and AEAD functions are backed by `sc-crypto-ffi` v0.2.0, which uses OpenSSL for the
FFI operations. The `Quic.AeadAlgorithm` interface supports AES-128-GCM and ChaCha20-Poly1305;
this package's `AeadAlgorithm` adds AES-256-GCM for the raw primitive surface.

Error mapping from `ScCrypto.CryptoError`:

- `invalidKeyLength` → `invalidKeyLength`
- `invalidNonceLength` → `invalidIvLength`
- `invalidCiphertextLength` → `authenticationFailed`
- `invalidBlockLength` → `invalidSampleLength`
- `invalidOutputLength` → `invalidOutputLength`
- `invalidLabel` → `invalidOutputLength`
- `invalidContext` → `invalidOutputLength`
- `authenticationFailed` → `authenticationFailed`
- `entropyUnavailable` is surfaced only on the `randomBytes` path, as
  `RandomError.entropyUnavailable`.
-/

namespace QuicCrypto

open Quic

/-- Convert the pure byte-list representation to `ByteArray`. -/
private def toByteArray (bytes : Bytes) : ByteArray :=
  ByteArray.mk bytes.toArray

/-- Convert a `ByteArray` to the pure byte-list representation. -/
private def fromByteArray (bytes : ByteArray) : Bytes :=
  bytes.toList

/-- Map a deterministic `ScCrypto` refusal to the QUIC refusal type.

`entropyUnavailable` is never produced by the HKDF, AEAD, or header-protection primitives;
the random-bytes path maps it to `RandomError.entropyUnavailable` instead. -/
private def mapCryptoError : ScCrypto.CryptoError → CryptoError
  | .invalidKeyLength => .invalidKeyLength
  | .invalidNonceLength => .invalidIvLength
  | .invalidCiphertextLength => .authenticationFailed
  | .invalidBlockLength => .invalidSampleLength
  | .invalidOutputLength => .invalidOutputLength
  | .invalidLabel => .invalidOutputLength
  | .invalidContext => .invalidOutputLength
  | .authenticationFailed => .authenticationFailed
  | .entropyUnavailable => .invalidOutputLength

/-- Lift a byte-array result across the error mapping. -/
private def mapResult (result : Except ScCrypto.CryptoError ByteArray) :
    Except CryptoError Bytes :=
  match result with
  | .ok bytes => .ok (fromByteArray bytes)
  | .error err => .error (mapCryptoError err)

/-! ## HKDF-SHA256 -/

/-- RFC 5869 HKDF-Extract with SHA-256: `HMAC-SHA256(salt, ikm)`. A zero-length salt is
treated as 32 zero bytes. -/
def hkdfExtract (salt ikm : Bytes) : Except CryptoError Bytes :=
  .ok (fromByteArray (ScCrypto.hkdfExtract (toByteArray salt) (toByteArray ikm)))

/-- RFC 5869 HKDF-Expand with SHA-256. A request above 255 blocks (8160 bytes) is refused
with `invalidOutputLength`; a zero-length request returns empty bytes. -/
def hkdfExpand (prk info : Bytes) (length : Nat) : Except CryptoError Bytes :=
  mapResult (ScCrypto.hkdfExpand (toByteArray prk) (toByteArray info) length)

/-- RFC 8446 §7.1 `HKDF-Expand-Label` with SHA-256 and an empty context, prepending
`"tls13 "` to `label`. A UTF-8 label above 249 bytes or an output length above 8160 bytes is
refused with `invalidOutputLength`. -/
def hkdfExpandLabel (secret : Bytes) (label : String) (length : Nat) :
    Except CryptoError Bytes :=
  mapResult (ScCrypto.hkdfExpandLabel (toByteArray secret) label ByteArray.empty length)

/-! ## AEAD -/

/-- The AEAD algorithms supported by this package: the two QUIC packet-protection
algorithms plus AES-256-GCM for the raw primitive surface. -/
inductive AeadAlgorithm where
  | aes128Gcm
  | aes256Gcm
  | chacha20Poly1305
  deriving Repr, DecidableEq, BEq

/-- Map the package algorithm to the `ScCrypto` algorithm. -/
private def AeadAlgorithm.toScCrypto : AeadAlgorithm → ScCrypto.AeadAlgorithm
  | .aes128Gcm => .aes128Gcm
  | .aes256Gcm => .aes256Gcm
  | .chacha20Poly1305 => .chacha20Poly1305

/-- Authenticated encryption with a 12-byte nonce and a 16-byte tag (RFC 5116 /
RFC 8439). Returns the ciphertext followed by the 16-byte tag. Key and nonce lengths are
validated up front; there is no unauthenticated mode. -/
def aeadSeal (alg : AeadAlgorithm) (key nonce aad plaintext : Bytes) :
    Except CryptoError Bytes :=
  mapResult (ScCrypto.aeadSeal alg.toScCrypto (toByteArray key) (toByteArray nonce)
    (toByteArray aad) (toByteArray plaintext))

/-- Authenticated decryption with a 12-byte nonce and a 16-byte tag. Returns the plaintext
only after the tag verifies; a bad tag, tampered ciphertext or associated data, or a
ciphertext shorter than the 16-byte tag is `authenticationFailed`. Key and nonce lengths are
validated up front. -/
def aeadOpen (alg : AeadAlgorithm) (key nonce aad ciphertext : Bytes) :
    Except CryptoError Bytes :=
  mapResult (ScCrypto.aeadOpen alg.toScCrypto (toByteArray key) (toByteArray nonce)
    (toByteArray aad) (toByteArray ciphertext))

/-! ## Header-protection blocks -/

/-- Encrypt one 16-byte block with AES-ECB: AES-128 for a 16-byte key and AES-256 for a
32-byte key, with padding disabled. Any other key length is `invalidKeyLength`; any block
length other than 16 is `invalidSampleLength`. Returns exactly 16 bytes. This is a low-level
header-protection primitive: QUIC sample offsets and header-mask logic stay in the consumer. -/
def aesEcbEncryptBlock (key block : Bytes) : Except CryptoError Bytes :=
  mapResult (ScCrypto.aesEcbEncryptBlock (toByteArray key) (toByteArray block))

/-- The 64-byte RFC 8439 §2.3 ChaCha20 block function output for a 32-byte key, 12-byte
nonce, and caller-supplied 32-bit block counter. Any key length other than 32 is
`invalidKeyLength`; any nonce length other than 12 is `invalidIvLength`. This is a low-level
header-protection primitive: QUIC sample offsets and header-mask logic stay in the consumer. -/
def chacha20Block (key nonce : Bytes) (counter : UInt32) : Except CryptoError Bytes :=
  mapResult (ScCrypto.chacha20Block (toByteArray key) (toByteArray nonce) counter)

/-- Map a root `Quic.AeadAlgorithm` to the package AEAD algorithm. -/
private def fromQuicAead : Quic.AeadAlgorithm → AeadAlgorithm
  | .aes128Gcm => .aes128Gcm
  | .chacha20Poly1305 => .chacha20Poly1305

/-- The little-endian `UInt32` from the first four bytes of `bytes`, or 0 if shorter. -/
private def littleEndianUInt32 (bytes : Bytes) : UInt32 :=
  match bytes with
  | b0 :: b1 :: b2 :: b3 :: _ =>
      b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) |||
        (b3.toUInt32 <<< 24)
  | _ => 0

/-- The 5-byte RFC 9001 §5.4 header-protection mask for `alg`, `hpKey`, and `sample`.

The header-protection key length and sample length are validated against the algorithm's
sizes, refusing with `invalidHpKeyLength` and `invalidSampleLength` respectively. AES-128-GCM
returns the first 5 bytes of one AES-ECB block of the sample under `hpKey`. ChaCha20-Poly1305
reads the sample's first 4 bytes as a little-endian block counter, uses sample bytes 4..15 as
the 12-byte nonce, and returns the first 5 bytes of the ChaCha20 block. -/
private def headerMask (alg : Quic.AeadAlgorithm) (hpKey sample : Bytes) :
    Except CryptoError Bytes :=
  if hpKey.length ≠ alg.hpKeyLength then .error .invalidHpKeyLength
  else if sample.length ≠ alg.sampleLength then .error .invalidSampleLength
  else
    match alg with
    | .aes128Gcm =>
        match aesEcbEncryptBlock hpKey sample with
        | .ok block => .ok (block.take 5)
        | .error err => .error err
    | .chacha20Poly1305 =>
        let counter := littleEndianUInt32 sample
        let nonce := (sample.drop 4).take 12
        match chacha20Block hpKey nonce counter with
        | .ok block => .ok (block.take 5)
        | .error err => .error err

/-! ## OS random bytes -/

/-- Refusals for OS random-byte generation. -/
inductive RandomError where
  | invalidOutputLength
  | entropyUnavailable
  deriving Repr, DecidableEq, BEq

/-- Largest length `RAND_bytes`'s `int` parameter accepts without truncation (`INT_MAX`). -/
private def maxRandomLength : Nat := 2147483647

/-- Draw `length` OS-backed random bytes from OpenSSL `RAND_bytes`. A zero-length request
returns empty bytes without touching the entropy source; a request above `2^31 - 1` is
refused up front with `invalidOutputLength`; an OpenSSL entropy failure maps to
`entropyUnavailable`. There is no deterministic fallback. -/
def randomBytes (length : Nat) : IO (Except RandomError Bytes) := do
  if length == 0 then
    return .ok []
  else if length > maxRandomLength then
    return .error .invalidOutputLength
  else
    match ← ScCrypto.randomBytes length with
    | .ok bytes => return .ok (fromByteArray bytes)
    | .error .entropyUnavailable => return .error .entropyUnavailable
    | .error .invalidOutputLength => return .error .invalidOutputLength
    | .error _ => return .error .entropyUnavailable

/-! ## Concrete `Quic.CryptoPrimitives` adapter -/

/-- The concrete `Quic.CryptoPrimitives` backed by `sc-crypto-ffi` v0.2.0.

`hkdfExtract` and `hkdfExpandLabel` (empty context) delegate to the package HKDF functions;
`aeadSeal` and `aeadOpen` map `Quic.AeadAlgorithm.aes128Gcm` and
`Quic.AeadAlgorithm.chacha20Poly1305` to the package algorithms with the ciphertext carrying
the 16-byte tag appended; and `headerMask` validates the header-protection key and sample
lengths and returns the 5-byte RFC 9001 §5.4 mask. -/
def primitives : Quic.CryptoPrimitives where
  hkdfExtract := hkdfExtract
  hkdfExpandLabel := hkdfExpandLabel
  aeadSeal := fun alg key nonce aad plaintext =>
    aeadSeal (fromQuicAead alg) key nonce aad plaintext
  aeadOpen := fun alg key nonce aad ciphertext =>
    aeadOpen (fromQuicAead alg) key nonce aad ciphertext
  headerMask := headerMask

end QuicCrypto
