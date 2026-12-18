import Quic.Error
import Quic.Varint

/-!
# Packet protection primitives and nonce construction (RFC 9001 §5)

`AeadAlgorithm` records the RFC 9001 §5.3–§5.4 key, IV, tag, header-protection key, sample,
and usage-limit sizes for the two cipher suites this core supports: `AEAD_AES_128_GCM` and
`AEAD_CHACHA20_POLY1305`. `CryptoPrimitives` is the caller-supplied primitive interface
(HKDF-Extract, HKDF-Expand-Label, AEAD seal/open, header mask, and randomness); the pure core
carries no FFI dependency, so callers inject concrete implementations and tests inject
deterministic ones.

`nonceBytes` forms the RFC 9001 §5.3 AEAD nonce by XORing the IV with the 62-bit packet number
in network byte order, left-padded with zeros to the IV length. `makeNonce` validates the IV
length and packet-number bound before constructing it.
-/

namespace Quic

/-- The AEAD algorithms with defined QUIC packet protection. -/
inductive AeadAlgorithm where
  | aes128Gcm
  | chacha20Poly1305
  deriving Repr, DecidableEq, BEq

namespace AeadAlgorithm

/-- AEAD key length in bytes. -/
def keyLength : AeadAlgorithm → Nat
  | .aes128Gcm => 16
  | .chacha20Poly1305 => 32

/-- AEAD IV (nonce) length in bytes. -/
def ivLength : AeadAlgorithm → Nat
  | .aes128Gcm => 12
  | .chacha20Poly1305 => 12

/-- AEAD authentication tag length in bytes. -/
def tagLength : AeadAlgorithm → Nat
  | .aes128Gcm => 16
  | .chacha20Poly1305 => 16

/-- Header-protection key length in bytes. -/
def hpKeyLength : AeadAlgorithm → Nat
  | .aes128Gcm => 16
  | .chacha20Poly1305 => 32

/-- Header-protection ciphertext sample length in bytes. -/
def sampleLength : AeadAlgorithm → Nat
  | .aes128Gcm => 16
  | .chacha20Poly1305 => 16

/-- Confidentiality limit: the number of packets that may be encrypted under one key. -/
def confidentialityLimit : AeadAlgorithm → Nat
  | .aes128Gcm => 2 ^ 23
  | .chacha20Poly1305 => 2 ^ 62

/-- Integrity limit: the number of authentication failures permitted in a connection. -/
def integrityLimit : AeadAlgorithm → Nat
  | .aes128Gcm => 2 ^ 52
  | .chacha20Poly1305 => 2 ^ 36

end AeadAlgorithm

/-- Caller-supplied cryptographic primitives for QUIC packet protection.

Every operation validates its inputs and returns a typed `CryptoError`; the pure core never
performs OS, network, clock, or FFI effects itself. `randomBytes` is part of the interface for
later connection-ID and token callers and is not called by the packet-protection core. -/
structure CryptoPrimitives where
  /-- HKDF-Extract with the selected hash (SHA-256 for the supported cipher suites). -/
  hkdfExtract : Bytes → Bytes → Except CryptoError Bytes
  /-- TLS 1.3 HKDF-Expand-Label with an empty context. -/
  hkdfExpandLabel : Bytes → String → Nat → Except CryptoError Bytes
  /-- AEAD seal: `alg key nonce aad plaintext` returns ciphertext with the tag appended. -/
  aeadSeal : AeadAlgorithm → Bytes → Bytes → Bytes → Bytes → Except CryptoError Bytes
  /-- AEAD open: `alg key nonce aad ciphertext` returns the plaintext when authentication
  succeeds and `.authenticationFailed` otherwise. -/
  aeadOpen : AeadAlgorithm → Bytes → Bytes → Bytes → Bytes → Except CryptoError Bytes
  /-- Header-protection mask of 5 bytes for the algorithm, hp key, and 16-byte sample. -/
  headerMask : AeadAlgorithm → Bytes → Bytes → Except CryptoError Bytes
  /-- `n` random bytes for connection IDs and tokens. -/
  randomBytes : Nat → IO (Except CryptoError Bytes)

/-- Element-wise XOR of two byte sequences, truncated to the shorter length. -/
def xorBytes : Bytes → Bytes → Bytes
  | a :: as, b :: bs => (a ^^^ b) :: xorBytes as bs
  | _, _ => []

/-- Big-endian, left-zero-padded encoding of the low `width` bytes of `n`. -/
def fixedWidthBytes (n width : Nat) : Bytes :=
  match width with
  | 0 => []
  | w + 1 =>
      Varint.byteOf (n / 256 ^ w) :: fixedWidthBytes (n % 256 ^ w) w

/-- The RFC 9001 §5.3 nonce: `iv XOR left-zero-padded packet number`. -/
def nonceBytes (iv : Bytes) (packetNumber : Nat) : Bytes :=
  xorBytes iv (fixedWidthBytes packetNumber iv.length)

/-- Construct an AEAD nonce from an IV and packet number, refusing an IV shorter than 8 bytes
and a packet number at or above `2^62`. -/
def makeNonce (iv : Bytes) (packetNumber : Nat) : Except CryptoError Bytes :=
  if iv.length < 8 then .error .invalidIvLength
  else if packetNumber ≥ 2 ^ 62 then .error .invalidPacketNumber
  else .ok (nonceBytes iv packetNumber)

end Quic
