import QuicCrypto
import Check
import Contracts.Support

/-!
# AEAD behavior

`QuicCrypto.aeadSeal` and `QuicCrypto.aeadOpen` over `QuicCrypto.AeadAlgorithm` produce the
NIST AES-128-GCM and AES-256-GCM vectors, the RFC 8439 and RFC 9001 Appendix A.5
ChaCha20-Poly1305 vectors, round-trip sealed plaintext, and refuse wrong key and nonce
lengths, short ciphertexts, and tampered tags, ciphertexts, and associated data beside valid
controls.
-/

namespace QuicCryptoCheck
namespace Contracts
namespace Aead

open Quic
open QuicCryptoCheck.Contracts.Support

private def hb (s : String) : Bytes := hexBytes s

private def sealCase (label : String) (alg : QuicCrypto.AeadAlgorithm)
    (key nonce aad plaintext sealed : Bytes) : CheckCase :=
  checkResultEq label (.ok sealed)
    (QuicCrypto.aeadSeal alg key nonce aad plaintext)

private def openCase (label : String) (alg : QuicCrypto.AeadAlgorithm)
    (key nonce aad plaintext sealed : Bytes) : CheckCase :=
  checkResultEq label (.ok plaintext)
    (QuicCrypto.aeadOpen alg key nonce aad sealed)

private def zeroKey128 : Bytes := hb "00000000000000000000000000000000"
private def zeroKey256 : Bytes :=
  hb "0000000000000000000000000000000000000000000000000000000000000000"
private def zeroNonce : Bytes := hb "000000000000000000000000"
private def nistNonce : Bytes := hb "cafebabefacedbaddecaf888"
private def nistAad : Bytes := hb "feedfacedeadbeeffeedfacedeadbeefabaddad2"
private def nistPlaintext : Bytes :=
  hb ("d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72" ++
      "1c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39")
private def oneBlock : Bytes := hb "00000000000000000000000000000000"

private def aes128Key16 : Bytes := hb "feffe9928665731c6d6a8f9467308308"
private def aes128Tc4Sealed : Bytes :=
  hb ("42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e" ++
      "21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e0915bc94fbc" ++
      "3221a5db94fae95ae7121a47")

private def aes256Key32 : Bytes :=
  hb "feffe9928665731c6d6a8f9467308308feffe9928665731c6d6a8f9467308308"
private def aes256Tc16Sealed : Bytes :=
  hb ("522dc1f099567d07f47f37a32a84427d643a8cdcbfe5c0c97598a2bd2555d1aa" ++
      "8cb08e48590dbb3da7b08b1056828838c5f61e6393ba7a0abcc9f66276fc6ece" ++
      "0f4e1768cddf8853bb2d551b")

private def chachaKey : Bytes :=
  hb "808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f"
private def chachaNonce : Bytes := hb "070000004041424344454647"
private def chachaAad : Bytes := hb "50515253c0c1c2c3c4c5c6c7"
private def chachaPlaintext : Bytes :=
  hb ("4c616469657320616e642047656e746c656d656e206f662074686520636c617373" ++
      "206f66202739393a204966204920636f756c64206f6666657220796f75206f6e6c" ++
      "79206f6e652074697020666f7220746865206675747572652c2073756e73637265" ++
      "656e20776f756c642062652069742e")
private def chachaSealed : Bytes :=
  hb ("d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d6" ++
      "3dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b36" ++
      "92ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc" ++
      "3ff4def08e4b7a9de576d26586cec64b61161ae10b594f09e26a7e902ecbd060" ++
      "0691")
private def chachaEmptySealed : Bytes := hb "a0784d7a4716f3feb4f64e7f4b39bf04"

private def a5Key : Bytes :=
  hb "c6d98ff3441c3fe1b2182094f69caa2ed4b716b65488960a7a984979fb23e1c8"
private def a5Nonce : Bytes := hb "e0459b3474bdd0e46d417eb0"
private def a5Aad : Bytes := hb "4200bff4"
private def a5Plaintext : Bytes := hb "01"
private def a5Sealed : Bytes := hb "655e5cd55c41f69080575d7999c25a5bfb"

private def vectorCases : List CheckCase :=
  [ sealCase "aes128/nist-tc1/seal" .aes128Gcm zeroKey128 zeroNonce [] []
      (hb "58e2fccefa7e3061367f1d57a4e7455a")
  , openCase "aes128/nist-tc1/open" .aes128Gcm zeroKey128 zeroNonce [] []
      (hb "58e2fccefa7e3061367f1d57a4e7455a")
  , sealCase "aes128/nist-tc2/seal" .aes128Gcm zeroKey128 zeroNonce [] oneBlock
      (hb "0388dace60b6a392f328c2b971b2fe78ab6e47d42cec13bdf53a67b21257bddf")
  , openCase "aes128/nist-tc2/open" .aes128Gcm zeroKey128 zeroNonce [] oneBlock
      (hb "0388dace60b6a392f328c2b971b2fe78ab6e47d42cec13bdf53a67b21257bddf")
  , sealCase "aes128/nist-tc4/seal" .aes128Gcm aes128Key16 nistNonce nistAad
      nistPlaintext aes128Tc4Sealed
  , openCase "aes128/nist-tc4/open" .aes128Gcm aes128Key16 nistNonce nistAad
      nistPlaintext aes128Tc4Sealed
  , sealCase "aes256/nist-tc13/seal" .aes256Gcm zeroKey256 zeroNonce [] []
      (hb "530f8afbc74536b9a963b4f1c4cb738b")
  , openCase "aes256/nist-tc13/open" .aes256Gcm zeroKey256 zeroNonce [] []
      (hb "530f8afbc74536b9a963b4f1c4cb738b")
  , sealCase "aes256/nist-tc16/seal" .aes256Gcm aes256Key32 nistNonce nistAad
      nistPlaintext aes256Tc16Sealed
  , openCase "aes256/nist-tc16/open" .aes256Gcm aes256Key32 nistNonce nistAad
      nistPlaintext aes256Tc16Sealed
  , sealCase "chacha20/rfc8439-2-8-2/seal" .chacha20Poly1305 chachaKey chachaNonce
      chachaAad chachaPlaintext chachaSealed
  , openCase "chacha20/rfc8439-2-8-2/open" .chacha20Poly1305 chachaKey chachaNonce
      chachaAad chachaPlaintext chachaSealed
  , sealCase "chacha20/empty-plaintext/seal" .chacha20Poly1305 chachaKey chachaNonce
      [] [] chachaEmptySealed
  , openCase "chacha20/empty-plaintext/open" .chacha20Poly1305 chachaKey chachaNonce
      [] [] chachaEmptySealed
  , sealCase "chacha20/a.5/seal" .chacha20Poly1305 a5Key a5Nonce a5Aad a5Plaintext
      a5Sealed
  , openCase "chacha20/a.5/open" .chacha20Poly1305 a5Key a5Nonce a5Aad a5Plaintext
      a5Sealed
  ]

private def roundTripCases (name : String) (alg : QuicCrypto.AeadAlgorithm)
    (key nonce aad plaintext expectedSealed : Bytes) : List CheckCase :=
  let sealResult : Except CryptoError Bytes :=
    QuicCrypto.aeadSeal alg key nonce aad plaintext
  let openResult : Except CryptoError Bytes :=
    match sealResult with
    | .ok sealed => QuicCrypto.aeadOpen alg key nonce aad sealed
    | .error err => .error err
  [ checkResultEq s!"{name}/roundtrip/seal-exact" (.ok expectedSealed) sealResult
  , checkEq s!"{name}/roundtrip/sealed-length" (some (plaintext.length + 16))
      (resultLength sealResult)
  , checkResultEq s!"{name}/roundtrip/open" (.ok plaintext) openResult
  ]

private def roundTripAll : List CheckCase :=
  roundTripCases "aes128" .aes128Gcm aes128Key16 nistNonce nistAad nistPlaintext
      aes128Tc4Sealed
  ++ roundTripCases "aes256" .aes256Gcm aes256Key32 nistNonce nistAad nistPlaintext
      aes256Tc16Sealed
  ++ roundTripCases "chacha20" .chacha20Poly1305 chachaKey chachaNonce chachaAad
      chachaPlaintext chachaSealed

private def malformedCases (name : String) (alg : QuicCrypto.AeadAlgorithm)
    (key nonce aad plaintext sealed : Bytes) : List CheckCase :=
  let wrongShortKey := repeatByte (key.length - 1) 0x5a
  let wrongLongKey := repeatByte (key.length + 1) 0x5a
  let shortNonce := nonce.take 11
  let longNonce := nonce ++ repeatByte 1 0
  [ checkResultEq s!"{name}/control-seal" (.ok sealed)
      (QuicCrypto.aeadSeal alg key nonce aad plaintext)
  , checkResultEq s!"{name}/control-open" (.ok plaintext)
      (QuicCrypto.aeadOpen alg key nonce aad sealed)
  , checkResultEq s!"{name}/seal-key-minus-1" (.error .invalidKeyLength)
      (QuicCrypto.aeadSeal alg wrongShortKey nonce aad plaintext)
  , checkResultEq s!"{name}/seal-key-plus-1" (.error .invalidKeyLength)
      (QuicCrypto.aeadSeal alg wrongLongKey nonce aad plaintext)
  , checkResultEq s!"{name}/open-key-minus-1" (.error .invalidKeyLength)
      (QuicCrypto.aeadOpen alg wrongShortKey nonce aad sealed)
  , checkResultEq s!"{name}/open-key-plus-1" (.error .invalidKeyLength)
      (QuicCrypto.aeadOpen alg wrongLongKey nonce aad sealed)
  , checkResultEq s!"{name}/seal-nonce-11" (.error .invalidIvLength)
      (QuicCrypto.aeadSeal alg key shortNonce aad plaintext)
  , checkResultEq s!"{name}/seal-nonce-13" (.error .invalidIvLength)
      (QuicCrypto.aeadSeal alg key longNonce aad plaintext)
  , checkResultEq s!"{name}/open-nonce-11" (.error .invalidIvLength)
      (QuicCrypto.aeadOpen alg key shortNonce aad sealed)
  , checkResultEq s!"{name}/open-nonce-13" (.error .invalidIvLength)
      (QuicCrypto.aeadOpen alg key longNonce aad sealed)
  , checkResultEq s!"{name}/open-empty-ciphertext" (.error .authenticationFailed)
      (QuicCrypto.aeadOpen alg key nonce aad [])
  , checkResultEq s!"{name}/open-truncated-15" (.error .authenticationFailed)
      (QuicCrypto.aeadOpen alg key nonce aad (sealed.take 15))
  , checkResultEq s!"{name}/open-flipped-tag" (.error .authenticationFailed)
      (QuicCrypto.aeadOpen alg key nonce aad (flipByteAt sealed (sealed.length - 1)))
  , checkResultEq s!"{name}/open-flipped-ciphertext" (.error .authenticationFailed)
      (QuicCrypto.aeadOpen alg key nonce aad (flipByteAt sealed 0))
  , checkResultEq s!"{name}/open-altered-aad" (.error .authenticationFailed)
      (QuicCrypto.aeadOpen alg key nonce (flipByteAt aad 0) sealed)
  , checkResultEq s!"{name}/control-seal-after" (.ok sealed)
      (QuicCrypto.aeadSeal alg key nonce aad plaintext)
  , checkResultEq s!"{name}/control-open-after" (.ok plaintext)
      (QuicCrypto.aeadOpen alg key nonce aad sealed)
  ]

private def malformedAll : List CheckCase :=
  malformedCases "aes128" .aes128Gcm aes128Key16 nistNonce nistAad nistPlaintext
      aes128Tc4Sealed
  ++ malformedCases "aes256" .aes256Gcm aes256Key32 nistNonce nistAad nistPlaintext
      aes256Tc16Sealed
  ++ malformedCases "chacha20" .chacha20Poly1305 chachaKey chachaNonce chachaAad
      chachaPlaintext chachaSealed

def aeadCases : List CheckCase := vectorCases ++ roundTripAll ++ malformedAll

def groups : List CheckGroup :=
  [ { name := "contract/aead1", cases := aeadCases } ]

end Aead
end Contracts
end QuicCryptoCheck
