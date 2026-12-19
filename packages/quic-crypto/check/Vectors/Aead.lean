import QuicCrypto
import Check
import Vectors.Support

/-!
# AEAD check vectors

NIST AES-128-GCM and AES-256-GCM known-answer vectors, the RFC 8439 ChaCha20-Poly1305 vector,
and the RFC 9001 Appendix A.5 sealed packet payload. Each algorithm is paired with key, nonce,
short-ciphertext, tampered-tag, tampered-ciphertext, and tampered-AAD refusals beside valid
controls.
-/

namespace QuicCryptoCheck
namespace Vectors
namespace Aead

open Quic
open Support

private def hb (s : String) : Bytes := hexBytes s

private def sealOk (label : String) (alg : QuicCrypto.AeadAlgorithm)
    (keyHex nonceHex aadHex plaintextHex sealedHex : String) : CheckCase :=
  checkOkHex label sealedHex
    (QuicCrypto.aeadSeal alg (hb keyHex) (hb nonceHex) (hb aadHex) (hb plaintextHex))

private def openOk (label : String) (alg : QuicCrypto.AeadAlgorithm)
    (keyHex nonceHex aadHex plaintextHex sealedHex : String) : CheckCase :=
  checkOkHex label plaintextHex
    (QuicCrypto.aeadOpen alg (hb keyHex) (hb nonceHex) (hb aadHex) (hb sealedHex))

private def zeroKey128 : String := "00000000000000000000000000000000"
private def zeroKey256 : String :=
  "0000000000000000000000000000000000000000000000000000000000000000"
private def zeroNonce : String := "000000000000000000000000"
private def nistNonce : String := "cafebabefacedbaddecaf888"
private def nistAad : String := "feedfacedeadbeeffeedfacedeadbeefabaddad2"
private def nistPlaintext : String :=
  "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72" ++
  "1c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39"

def aes128Cases : List CheckCase :=
  [ sealOk "nist-tc1/seal" .aes128Gcm zeroKey128 zeroNonce "" ""
      "58e2fccefa7e3061367f1d57a4e7455a"
  , openOk "nist-tc1/open" .aes128Gcm zeroKey128 zeroNonce "" ""
      "58e2fccefa7e3061367f1d57a4e7455a"
  , sealOk "nist-tc2/seal" .aes128Gcm zeroKey128 zeroNonce ""
      "00000000000000000000000000000000"
      "0388dace60b6a392f328c2b971b2fe78ab6e47d42cec13bdf53a67b21257bddf"
  , openOk "nist-tc2/open" .aes128Gcm zeroKey128 zeroNonce ""
      "00000000000000000000000000000000"
      "0388dace60b6a392f328c2b971b2fe78ab6e47d42cec13bdf53a67b21257bddf"
  , sealOk "nist-tc4/seal" .aes128Gcm "feffe9928665731c6d6a8f9467308308"
      nistNonce nistAad nistPlaintext
      ("42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e" ++
        "21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e0915bc94fbc" ++
        "3221a5db94fae95ae7121a47")
  , openOk "nist-tc4/open" .aes128Gcm "feffe9928665731c6d6a8f9467308308"
      nistNonce nistAad nistPlaintext
      ("42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e" ++
        "21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e0915bc94fbc" ++
        "3221a5db94fae95ae7121a47")
  ]

private def aes256Key16 : String :=
  "feffe9928665731c6d6a8f9467308308feffe9928665731c6d6a8f9467308308"

def aes256Cases : List CheckCase :=
  [ sealOk "nist-tc13/seal" .aes256Gcm zeroKey256 zeroNonce "" ""
      "530f8afbc74536b9a963b4f1c4cb738b"
  , openOk "nist-tc13/open" .aes256Gcm zeroKey256 zeroNonce "" ""
      "530f8afbc74536b9a963b4f1c4cb738b"
  , sealOk "nist-tc16/seal" .aes256Gcm aes256Key16 nistNonce nistAad nistPlaintext
      ("522dc1f099567d07f47f37a32a84427d643a8cdcbfe5c0c97598a2bd2555d1aa" ++
        "8cb08e48590dbb3da7b08b1056828838c5f61e6393ba7a0abcc9f66276fc6ece" ++
        "0f4e1768cddf8853bb2d551b")
  , openOk "nist-tc16/open" .aes256Gcm aes256Key16 nistNonce nistAad nistPlaintext
      ("522dc1f099567d07f47f37a32a84427d643a8cdcbfe5c0c97598a2bd2555d1aa" ++
        "8cb08e48590dbb3da7b08b1056828838c5f61e6393ba7a0abcc9f66276fc6ece" ++
        "0f4e1768cddf8853bb2d551b")
  ]

private def chachaKey : String :=
  "808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f"
private def chachaNonce : String := "070000004041424344454647"
private def chachaAad : String := "50515253c0c1c2c3c4c5c6c7"
private def chachaPlaintext : String :=
  "4c616469657320616e642047656e746c656d656e206f662074686520636c617373" ++
  "206f66202739393a204966204920636f756c64206f6666657220796f75206f6e6c" ++
  "79206f6e652074697020666f7220746865206675747572652c2073756e73637265" ++
  "656e20776f756c642062652069742e"
private def chachaSealed : String :=
  "d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d6" ++
  "3dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b36" ++
  "92ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc" ++
  "3ff4def08e4b7a9de576d26586cec64b61161ae10b594f09e26a7e902ecbd060" ++
  "0691"

def chachaCases : List CheckCase :=
  [ sealOk "rfc8439-2-8-2/seal" .chacha20Poly1305 chachaKey chachaNonce chachaAad
      chachaPlaintext chachaSealed
  , openOk "rfc8439-2-8-2/open" .chacha20Poly1305 chachaKey chachaNonce chachaAad
      chachaPlaintext chachaSealed
  , sealOk "rfc8439-empty/seal" .chacha20Poly1305 chachaKey chachaNonce "" ""
      "a0784d7a4716f3feb4f64e7f4b39bf04"
  , openOk "rfc8439-empty/open" .chacha20Poly1305 chachaKey chachaNonce "" ""
      "a0784d7a4716f3feb4f64e7f4b39bf04"
  , sealOk "a.5/seal" .chacha20Poly1305
      "c6d98ff3441c3fe1b2182094f69caa2ed4b716b65488960a7a984979fb23e1c8"
      "e0459b3474bdd0e46d417eb0" "4200bff4" "01"
      "655e5cd55c41f69080575d7999c25a5bfb"
  , openOk "a.5/open" .chacha20Poly1305
      "c6d98ff3441c3fe1b2182094f69caa2ed4b716b65488960a7a984979fb23e1c8"
      "e0459b3474bdd0e46d417eb0" "4200bff4" "01"
      "655e5cd55c41f69080575d7999c25a5bfb"
  ]

private def malformedCases (name : String) (alg : QuicCrypto.AeadAlgorithm)
    (key nonce aad plaintext : Bytes) : List CheckCase :=
  let sealedResult := QuicCrypto.aeadSeal alg key nonce aad plaintext
  let sealed := okOrEmpty sealedResult
  let wrongKey := key ++ repeatByte 1 0
  let shortKey := key.take (key.length - 1)
  let wrongNonce := nonce ++ repeatByte 1 0
  let shortNonce := nonce.take 11
  let shortCiphertext := sealed.take 15
  [ checkResultSize s!"{name}/control-seal-length" (plaintext.length + 16) sealedResult
  , checkOkHex s!"{name}/control-open" (hexOfBytes plaintext)
      (QuicCrypto.aeadOpen alg key nonce aad sealed)
  , checkErr s!"{name}/seal-key-too-long" .invalidKeyLength
      (QuicCrypto.aeadSeal alg wrongKey nonce aad plaintext)
  , checkErr s!"{name}/seal-key-too-short" .invalidKeyLength
      (QuicCrypto.aeadSeal alg shortKey nonce aad plaintext)
  , checkErr s!"{name}/seal-nonce-too-long" .invalidIvLength
      (QuicCrypto.aeadSeal alg key wrongNonce aad plaintext)
  , checkErr s!"{name}/seal-nonce-too-short" .invalidIvLength
      (QuicCrypto.aeadSeal alg key shortNonce aad plaintext)
  , checkErr s!"{name}/open-key-too-long" .invalidKeyLength
      (QuicCrypto.aeadOpen alg wrongKey nonce aad sealed)
  , checkErr s!"{name}/open-key-too-short" .invalidKeyLength
      (QuicCrypto.aeadOpen alg shortKey nonce aad sealed)
  , checkErr s!"{name}/open-nonce-too-long" .invalidIvLength
      (QuicCrypto.aeadOpen alg key wrongNonce aad sealed)
  , checkErr s!"{name}/open-nonce-too-short" .invalidIvLength
      (QuicCrypto.aeadOpen alg key shortNonce aad sealed)
  , checkErr s!"{name}/open-empty-ciphertext" .authenticationFailed
      (QuicCrypto.aeadOpen alg key nonce aad [])
  , checkErr s!"{name}/open-15-byte-ciphertext" .authenticationFailed
      (QuicCrypto.aeadOpen alg key nonce aad shortCiphertext)
  , checkErr s!"{name}/open-bad-tag" .authenticationFailed
      (QuicCrypto.aeadOpen alg key nonce aad
        (flipByteAt sealed (sealed.length - 1)))
  , checkErr s!"{name}/open-tampered-ciphertext" .authenticationFailed
      (QuicCrypto.aeadOpen alg key nonce aad (flipByteAt sealed 0))
  , checkErr s!"{name}/open-tampered-aad" .authenticationFailed
      (QuicCrypto.aeadOpen alg key nonce (aad ++ repeatByte 1 0) sealed)
  , checkErr s!"{name}/seal-precedence-key-before-nonce" .invalidKeyLength
      (QuicCrypto.aeadSeal alg wrongKey wrongNonce aad plaintext)
  , checkErr s!"{name}/open-precedence-key-before-nonce" .invalidKeyLength
      (QuicCrypto.aeadOpen alg wrongKey wrongNonce aad sealed)
  , checkErr s!"{name}/open-precedence-nonce-before-ciphertext" .invalidIvLength
      (QuicCrypto.aeadOpen alg key wrongNonce aad [])
  , checkOkHex s!"{name}/control-open-after" (hexOfBytes plaintext)
      (QuicCrypto.aeadOpen alg key nonce aad sealed)
  ]

private def malformedKey (alg : QuicCrypto.AeadAlgorithm) : Bytes :=
  match alg with
  | .aes128Gcm => repeatByte 16 0
  | .aes256Gcm => repeatByte 32 0
  | .chacha20Poly1305 => repeatByte 32 0

private def malformedNonce : Bytes := hb "000102030405060708090a0b"
private def malformedAad : Bytes := hb "aabbcc"
private def malformedPlaintext : Bytes := hb "00112233445566778899aabbccddeeff"

def malformedCasesFor (name : String) (alg : QuicCrypto.AeadAlgorithm) : List CheckCase :=
  malformedCases name alg (malformedKey alg) malformedNonce malformedAad malformedPlaintext

def groups : List CheckGroup :=
  [ { name := "aead/aes128gcm", cases := aes128Cases }
  , { name := "aead/aes256gcm", cases := aes256Cases }
  , { name := "aead/chacha20poly1305", cases := chachaCases }
  , { name := "aead/malformed", cases :=
      malformedCasesFor "aes128gcm" .aes128Gcm ++
      malformedCasesFor "aes256gcm" .aes256Gcm ++
      malformedCasesFor "chacha20poly1305" .chacha20Poly1305 }
  ]

end Aead
end Vectors
end QuicCryptoCheck
