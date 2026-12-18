import Quic
import QuicCheck.Check

/-!
# Behavior contracts for `Quic.Crypto`

Public-API contract scenarios for nonce construction and AEAD algorithm limits: exact RFC 9001
Appendix A.5 nonce bytes, left-zero-padded small packet numbers, malformed IV and packet-number
refusal beside valid controls, and the key, IV, tag, header-protection, sample, and usage-limit
sizes of each supported AEAD algorithm.
-/

namespace QuicCheck
namespace Contracts
namespace Crypto

open Quic
open QuicCheck

private def okBytes (b : Bytes) : Except CryptoError Bytes := .ok b
private def errBytes (e : CryptoError) : Except CryptoError Bytes := .error e

private def a5Iv : Bytes :=
  [0xe0, 0x45, 0x9b, 0x34, 0x74, 0xbd, 0xd0, 0xe4, 0x4a, 0x41, 0xc1, 0x44]

private def a5Nonce : Bytes :=
  [0xe0, 0x45, 0x9b, 0x34, 0x74, 0xbd, 0xd0, 0xe4, 0x6d, 0x41, 0x7e, 0xb0]

private def a5IvPn1 : Bytes :=
  [0xe0, 0x45, 0x9b, 0x34, 0x74, 0xbd, 0xd0, 0xe4, 0x4a, 0x41, 0xc1, 0x45]

private def zeroIv : Bytes := List.replicate 12 (0 : UInt8)

private def zeroIvPn0102 : Bytes :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2]

private def zeroIvMaxPn : Bytes :=
  [0, 0, 0, 0, 0x3f, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]

private def zeroIv8Pn1 : Bytes :=
  [0, 0, 0, 0, 0, 0, 0, 1]

/-- RFC 9001 §5.3 nonce construction: exact A.5 nonce, left-zero-padded packet numbers,
and malformed IV and packet-number refusals paired with valid controls in the same group. -/
def nonceCases : List CheckCase :=
  [ checkEq "a.5/rfc9001-nonce" (okBytes a5Nonce) (makeNonce a5Iv 654360564)
  , checkEq "left-pad/pn-0" (okBytes a5Iv) (makeNonce a5Iv 0)
  , checkEq "left-pad/pn-1" (okBytes a5IvPn1) (makeNonce a5Iv 1)
  , checkEq "left-pad/zero-iv-0x0102" (okBytes zeroIvPn0102)
      (makeNonce zeroIv 0x0102)
  , checkEq "refuse/iv-7-bytes" (errBytes .invalidIvLength)
      (makeNonce (List.replicate 7 (0 : UInt8)) 1)
  , checkEq "control/iv-8-bytes" (okBytes zeroIv8Pn1)
      (makeNonce (List.replicate 8 (0 : UInt8)) 1)
  , checkEq "refuse/pn-2^62" (errBytes .invalidPacketNumber)
      (makeNonce a5Iv (2 ^ 62))
  , checkEq "control/pn-2^62-1" (okBytes zeroIvMaxPn)
      (makeNonce zeroIv (2 ^ 62 - 1))
  ]

/-- RFC 9001 §5.3–§5.4 key, IV, tag, header-protection key, sample, and usage-limit sizes. -/
def limitCases : List CheckCase :=
  [ checkEq "aes128/keyLength" 16 (AeadAlgorithm.keyLength .aes128Gcm)
  , checkEq "aes128/ivLength" 12 (AeadAlgorithm.ivLength .aes128Gcm)
  , checkEq "aes128/tagLength" 16 (AeadAlgorithm.tagLength .aes128Gcm)
  , checkEq "aes128/hpKeyLength" 16 (AeadAlgorithm.hpKeyLength .aes128Gcm)
  , checkEq "aes128/sampleLength" 16 (AeadAlgorithm.sampleLength .aes128Gcm)
  , checkEq "aes128/confidentialityLimit" (2 ^ 23)
      (AeadAlgorithm.confidentialityLimit .aes128Gcm)
  , checkEq "aes128/integrityLimit" (2 ^ 52)
      (AeadAlgorithm.integrityLimit .aes128Gcm)
  , checkEq "chacha20/keyLength" 32 (AeadAlgorithm.keyLength .chacha20Poly1305)
  , checkEq "chacha20/ivLength" 12 (AeadAlgorithm.ivLength .chacha20Poly1305)
  , checkEq "chacha20/tagLength" 16 (AeadAlgorithm.tagLength .chacha20Poly1305)
  , checkEq "chacha20/hpKeyLength" 32 (AeadAlgorithm.hpKeyLength .chacha20Poly1305)
  , checkEq "chacha20/sampleLength" 16 (AeadAlgorithm.sampleLength .chacha20Poly1305)
  , checkEq "chacha20/confidentialityLimit" (2 ^ 62)
      (AeadAlgorithm.confidentialityLimit .chacha20Poly1305)
  , checkEq "chacha20/integrityLimit" (2 ^ 36)
      (AeadAlgorithm.integrityLimit .chacha20Poly1305)
  ]

def groups : List CheckGroup :=
  [ { name := "contract/crypto/nonce", cases := nonceCases }
  , { name := "contract/crypto/limits", cases := limitCases }
  ]

end Crypto
end Contracts
end QuicCheck
