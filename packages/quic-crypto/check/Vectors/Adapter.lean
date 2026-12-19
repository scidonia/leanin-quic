import QuicCrypto
import Check
import Vectors.Support

/-!
# `Quic.CryptoPrimitives` adapter check vectors

RFC 9001 Appendix A.1 client and server Initial key derivation, Appendix A.2 AES-ECB header
mask/apply/remove round-trip, Appendix A.5 ChaCha20-Poly1305 seal/open/key update and header
mask, and malformed adapter inputs paired with valid controls, all observed through
`Quic.Keys` and `Quic.Protection` over `QuicCrypto.primitives`.
-/

namespace QuicCryptoCheck
namespace Vectors
namespace Adapter

open Quic
open Support

private def hb (s : String) : Bytes := hexBytes s

private def okBytes (b : Bytes) : Except ProtectionError Bytes := .ok b
private def errBytes (e : ProtectionError) : Except ProtectionError Bytes := .error e
private def okCrypto (b : Bytes) : Except CryptoError Bytes := .ok b
private def okKeys (k : PacketKeys) : Except CryptoError PacketKeys := .ok k

private def a1Cid : Bytes := hb "8394c8f03e515708"
private def a1InitialSecret : Bytes :=
  hb "7db5df06e7a69e432496adedb00851923595221596ae2ae9fb8115c1e9ed0a44"
private def a1ClientSecret : Bytes :=
  hb "c00cf151ca5be075ed0ebfb5c80323c42d6b7db67881289af4008f1f6c357aea"
private def a1ClientKey : Bytes := hb "1f369613dd76d5467730efcbe3b1a22d"
private def a1ClientIv : Bytes := hb "fa044b2f42a3fd3b46fb255c"
private def a1ClientHp : Bytes := hb "9f50449e04a0e810283a1e9933adedd2"
private def a1ServerSecret : Bytes :=
  hb "3c199828fd139efd216c155ad844cc81fb82fa8d7446fa7d78be803acdda951b"
private def a1ServerKey : Bytes := hb "cf3a5331653c364c88f0f379b6067e37"
private def a1ServerIv : Bytes := hb "0ac1493ca1905853b0bba03e"
private def a1ServerHp : Bytes := hb "c206b8d9b9f0f37644430b490eeaa314"

private def clientInitialKeys : PacketKeys :=
  ⟨.aes128Gcm, a1ClientSecret, a1ClientKey, a1ClientIv, a1ClientHp⟩
private def serverInitialKeys : PacketKeys :=
  ⟨.aes128Gcm, a1ServerSecret, a1ServerKey, a1ServerIv, a1ServerHp⟩

private def a2Header : Bytes :=
  hb "c300000001088394c8f03e5157080000449e00000002"
private def a2Sample : Bytes := hb "d1b1c98dd7689fb8ec11d242b123dc9b"
private def a2Mask : Bytes := hb "437b9aec36"
private def a2ProtectedHeader : Bytes :=
  hb "c000000001088394c8f03e5157080000449e7b9aec34"
private def a2Packet : Bytes := a2Header ++ a2Sample
private def a2ProtectedPacket : Bytes := a2ProtectedHeader ++ a2Sample

private def a5Secret : Bytes :=
  hb "9ac312a7f877468ebe69422748ad00a15443f18203a07d6060f688f30f21632b"
private def a5Key : Bytes :=
  hb "c6d98ff3441c3fe1b2182094f69caa2ed4b716b65488960a7a984979fb23e1c8"
private def a5Iv : Bytes := hb "e0459b3474bdd0e44a41c144"
private def a5Hp : Bytes :=
  hb "25a282b9e82f06f21f488917a4fc8f1b73573685608597d0efcb076b0ab7a7a4"
private def a5Ku : Bytes :=
  hb "1223504755036d556342ee9361d253421a826c9ecdf3c7148684b36b714881f9"
private def a5UpdatedKey : Bytes :=
  hb "777ec1a510f50ec05d08d554ea5ef34a42c12200bb0f5a59c95908c9cd9189d2"
private def a5UpdatedIv : Bytes := hb "4159d18afd0156a1e564d16c"
private def a5Nonce : Bytes := hb "e0459b3474bdd0e46d417eb0"
private def a5Keys : PacketKeys :=
  ⟨.chacha20Poly1305, a5Secret, a5Key, a5Iv, a5Hp⟩
private def a5UpdatedKeys : PacketKeys :=
  ⟨.chacha20Poly1305, a5Ku, a5UpdatedKey, a5UpdatedIv, a5Hp⟩
private def a5Header : Bytes := hb "4200bff4"
private def a5Plaintext : Bytes := hb "01"
private def a5Ciphertext : Bytes := hb "655e5cd55c41f69080575d7999c25a5bfb"
private def a5Sample : Bytes := hb "5e5cd55c41f69080575d7999c25a5bfb"
private def a5Mask : Bytes := hb "aefefe7d03"
private def a5Packet : Bytes := hb "4cfe4189655e5cd55c41f69080575d7999c25a5bfb"
private def a5UnprotectedPacket : Bytes := a5Header ++ a5Ciphertext

/-- RFC 9001 Appendix A.1 initial secret and client/server Initial key derivation through the
adapter value. -/
def a1Cases : List CheckCase :=
  let prim := QuicCrypto.primitives
  [ checkEq "extract/initial-secret" (okCrypto a1InitialSecret)
      (prim.hkdfExtract initialSalt a1Cid)
  , checkEq "derive-initial-secret/client" (okCrypto a1ClientSecret)
      (initialDirectionSecret prim a1Cid .client)
  , checkEq "derive-initial-secret/server" (okCrypto a1ServerSecret)
      (initialDirectionSecret prim a1Cid .server)
  , checkEq "derive-initial-keys/client" (okKeys clientInitialKeys)
      (deriveInitialKeys prim a1Cid .client)
  , checkEq "derive-initial-keys/server" (okKeys serverInitialKeys)
      (deriveInitialKeys prim a1Cid .server)
  ]

/-- RFC 9001 Appendix A.2 AES-ECB header mask, apply, remove, and round-trip through the
adapter value. -/
def a2Cases : List CheckCase :=
  let prim := QuicCrypto.primitives
  [ checkEq "sample" (okBytes a2Sample) (headerProtectionSample 18 a2ProtectedPacket)
  , checkEq "mask" (okBytes a2Mask)
      (computeHeaderMask prim clientInitialKeys 18 a2ProtectedPacket)
  , checkEq "apply-mask" (okBytes a2ProtectedHeader)
      (applyHeaderMask 18 a2Mask a2Header)
  , checkEq "remove-mask" (okBytes a2Header)
      (removeHeaderMask 18 a2Mask a2ProtectedHeader)
  , checkEq "apply-header-protection" (okBytes a2ProtectedPacket)
      (applyHeaderProtection prim clientInitialKeys 18 a2Packet)
  , checkEq "remove-header-protection" (okBytes a2Packet)
      (removeHeaderProtection prim clientInitialKeys 18 a2ProtectedPacket)
  , checkEq "round-trip" (okBytes a2Packet)
      (applyHeaderProtection prim clientInitialKeys 18 a2Packet
        >>= removeHeaderProtection prim clientInitialKeys 18)
  ]

/-- RFC 9001 Appendix A.5 ChaCha20-Poly1305 seal/open, key update, and header mask through
the adapter value. -/
def a5Cases : List CheckCase :=
  let prim := QuicCrypto.primitives
  let updated := updateKeys prim a5Keys
  [ checkEq "derive-packet-keys" (okKeys a5Keys)
      (derivePacketKeys prim .chacha20Poly1305 a5Secret)
  , checkEq "nonce" (okCrypto a5Nonce) (makeNonce a5Iv 654360564)
  , checkEq "seal" (okCrypto a5Ciphertext)
      (sealPayload prim a5Keys 654360564 a5Header a5Plaintext)
  , checkEq "open" (okCrypto a5Plaintext)
      (openPayload prim a5Keys 654360564 a5Header a5Ciphertext)
  , checkEq "update-keys" (okKeys a5UpdatedKeys) updated
  , checkEq "update-keys/hp-preserved"
      (match updated with
       | .ok keys => keys.hpKey == a5Hp && keys.algorithm == .chacha20Poly1305
       | .error _ => false)
      true
  , checkEq "mask" (okBytes a5Mask)
      (computeHeaderMask prim a5Keys 1 a5Packet)
  , checkEq "apply-mask" (okBytes a5Packet)
      (applyHeaderMask 1 a5Mask a5UnprotectedPacket)
  , checkEq "remove-mask" (okBytes a5UnprotectedPacket)
      (removeHeaderMask 1 a5Mask a5Packet)
  , checkEq "apply-header-protection" (okBytes a5Packet)
      (applyHeaderProtection prim a5Keys 1 a5UnprotectedPacket)
  , checkEq "remove-header-protection" (okBytes a5UnprotectedPacket)
      (removeHeaderProtection prim a5Keys 1 a5Packet)
  ]

private def badAesHpKey : Bytes := a1ClientHp.take 15
private def badChachaHpKey : Bytes := a5Hp.take 31
private def badSample : Bytes := a2Sample.take 15

/-- Malformed header-protection key and sample inputs paired with valid mask controls. -/
def headerMalformedCases : List CheckCase :=
  let prim := QuicCrypto.primitives
  let badA5HpKeys : PacketKeys := { a5Keys with hpKey := badChachaHpKey }
  [ checkEq "aes128/control-mask" (okCrypto a2Mask)
      (prim.headerMask .aes128Gcm a1ClientHp a2Sample)
  , checkEq "chacha20/control-mask" (okCrypto a5Mask)
      (prim.headerMask .chacha20Poly1305 a5Hp a5Sample)
  , checkResultSize "aes128/mask-length-5" 5
      (prim.headerMask .aes128Gcm a1ClientHp a2Sample)
  , checkResultSize "chacha20/mask-length-5" 5
      (prim.headerMask .chacha20Poly1305 a5Hp a5Sample)
  , checkErr "aes128/hp-key-15" .invalidHpKeyLength
      (prim.headerMask .aes128Gcm badAesHpKey a2Sample)
  , checkErr "chacha20/hp-key-31" .invalidHpKeyLength
      (prim.headerMask .chacha20Poly1305 badChachaHpKey a5Sample)
  , checkErr "aes128/sample-15" .invalidSampleLength
      (prim.headerMask .aes128Gcm a1ClientHp badSample)
  , checkErr "chacha20/sample-17" .invalidSampleLength
      (prim.headerMask .chacha20Poly1305 a5Hp (a5Sample ++ repeatByte 1 0))
  , checkErr "aes128/precedence-key-before-sample" .invalidHpKeyLength
      (prim.headerMask .aes128Gcm badAesHpKey badSample)
  , checkEq "protection/control-mask" (okBytes a5Mask)
      (computeHeaderMask prim a5Keys 1 a5Packet)
  , checkEq "protection/bad-hp-key" (errBytes (.crypto .invalidHpKeyLength))
      (computeHeaderMask prim badA5HpKeys 1 a5Packet)
  , checkEq "protection/control-apply" (okBytes a5Packet)
      (applyHeaderProtection prim a5Keys 1 a5UnprotectedPacket)
  , checkEq "protection/bad-hp-key-apply" (errBytes (.crypto .invalidHpKeyLength))
      (applyHeaderProtection prim badA5HpKeys 1 a5UnprotectedPacket)
  , checkEq "aes128/control-mask-after" (okCrypto a2Mask)
      (prim.headerMask .aes128Gcm a1ClientHp a2Sample)
  ]

private def badAesKey : PacketKeys :=
  { clientInitialKeys with key := a1ClientKey.take 15 }
private def longAesKey : PacketKeys :=
  { clientInitialKeys with key := a1ClientKey ++ repeatByte 1 0 }
private def badA5Key : PacketKeys :=
  { a5Keys with key := a5Key.take 31 }
private def badAesIv : PacketKeys :=
  { clientInitialKeys with iv := a1ClientIv.take 11 }
private def badA5Iv : PacketKeys :=
  { a5Keys with iv := a5Iv.take 11 }

/-- Malformed AEAD key, nonce, associated-data, and ciphertext inputs paired with valid
seal/open controls through both the adapter fields and `Quic.Protection`. -/
def payloadMalformedCases : List CheckCase :=
  let prim := QuicCrypto.primitives
  let a2Aad : Bytes := [0x01, 0x02]
  let a2Plaintext : Bytes := [0x03, 0x04, 0x05]
  let a2Ciphertext := okOrEmpty (sealPayload prim clientInitialKeys 2 a2Aad a2Plaintext)
  let directAesKey := repeatByte 16 0
  let directAesNonce := repeatByte 12 0
  let directAesPlaintext := repeatByte 16 0
  let directSealed : Bytes :=
    hb "0388dace60b6a392f328c2b971b2fe78ab6e47d42cec13bdf53a67b21257bddf"
  [ checkEq "control/seal-chacha" (okCrypto a5Ciphertext)
      (sealPayload prim a5Keys 654360564 a5Header a5Plaintext)
  , checkEq "control/open-chacha" (okCrypto a5Plaintext)
      (openPayload prim a5Keys 654360564 a5Header a5Ciphertext)
  , checkEq "control/open-aes" (okCrypto a2Plaintext)
      (openPayload prim clientInitialKeys 2 a2Aad a2Ciphertext)
  , checkEq "control/direct-chacha" (okCrypto a5Ciphertext)
      (prim.aeadSeal .chacha20Poly1305 a5Key a5Nonce a5Header a5Plaintext)
  , checkEq "control/direct-aes" (okCrypto directSealed)
      (prim.aeadSeal .aes128Gcm directAesKey directAesNonce [] directAesPlaintext)
  , checkErr "direct-chacha/key-31" .invalidKeyLength
      (prim.aeadSeal .chacha20Poly1305 (a5Key.take 31) a5Nonce a5Header a5Plaintext)
  , checkErr "direct-chacha/key-33" .invalidKeyLength
      (prim.aeadSeal .chacha20Poly1305 (a5Key ++ repeatByte 1 0) a5Nonce a5Header a5Plaintext)
  , checkErr "direct-aes128/key-15" .invalidKeyLength
      (prim.aeadSeal .aes128Gcm (directAesKey.take 15) directAesNonce [] directAesPlaintext)
  , checkErr "direct-chacha/nonce-11" .invalidIvLength
      (prim.aeadSeal .chacha20Poly1305 a5Key (a5Nonce.take 11) a5Header a5Plaintext)
  , checkErr "direct-chacha/nonce-13" .invalidIvLength
      (prim.aeadSeal .chacha20Poly1305 a5Key (a5Nonce ++ repeatByte 1 0) a5Header a5Plaintext)
  , checkErr "direct-aes128/nonce-11" .invalidIvLength
      (prim.aeadSeal .aes128Gcm directAesKey (directAesNonce.take 11) []
        directAesPlaintext)
  , checkErr "direct/open-empty-ciphertext" .authenticationFailed
      (prim.aeadOpen .chacha20Poly1305 a5Key a5Nonce a5Header [])
  , checkErr "direct/open-short-ciphertext" .authenticationFailed
      (prim.aeadOpen .chacha20Poly1305 a5Key a5Nonce a5Header (a5Ciphertext.take 15))
  , checkErr "direct/open-bad-tag" .authenticationFailed
      (prim.aeadOpen .chacha20Poly1305 a5Key a5Nonce a5Header
        (flipByteAt a5Ciphertext (a5Ciphertext.length - 1)))
  , checkErr "direct/open-tampered-ciphertext" .authenticationFailed
      (prim.aeadOpen .chacha20Poly1305 a5Key a5Nonce a5Header (flipByteAt a5Ciphertext 0))
  , checkErr "direct/open-tampered-aad" .authenticationFailed
      (prim.aeadOpen .chacha20Poly1305 a5Key a5Nonce (a5Header ++ repeatByte 1 0) a5Ciphertext)
  , checkErr "direct/open-short-ciphertext-aes" .authenticationFailed
      (prim.aeadOpen .aes128Gcm directAesKey directAesNonce [] (directSealed.take 15))
  , checkErr "protection/seal-aes-key-15" .invalidKeyLength
      (sealPayload prim badAesKey 2 a2Aad a2Plaintext)
  , checkErr "protection/seal-aes-key-17" .invalidKeyLength
      (sealPayload prim longAesKey 2 a2Aad a2Plaintext)
  , checkErr "protection/open-aes-key-15" .invalidKeyLength
      (openPayload prim badAesKey 2 a2Aad a2Ciphertext)
  , checkErr "protection/seal-chacha-key-31" .invalidKeyLength
      (sealPayload prim badA5Key 654360564 a5Header a5Plaintext)
  , checkErr "protection/seal-aes-iv-11" .invalidIvLength
      (sealPayload prim badAesIv 2 a2Aad a2Plaintext)
  , checkErr "protection/open-aes-iv-11" .invalidIvLength
      (openPayload prim badAesIv 2 a2Aad a2Ciphertext)
  , checkErr "protection/seal-chacha-iv-11" .invalidIvLength
      (sealPayload prim badA5Iv 654360564 a5Header a5Plaintext)
  , checkErr "protection/open-chacha-iv-11" .invalidIvLength
      (openPayload prim badA5Iv 654360564 a5Header a5Ciphertext)
  , checkErr "protection/open-short-ciphertext" .authenticationFailed
      (openPayload prim a5Keys 654360564 a5Header (a5Ciphertext.take 15))
  , checkErr "protection/open-tampered-tag" .authenticationFailed
      (openPayload prim a5Keys 654360564 a5Header
        (flipByteAt a5Ciphertext (a5Ciphertext.length - 1)))
  , checkErr "protection/open-tampered-ciphertext" .authenticationFailed
      (openPayload prim a5Keys 654360564 a5Header (flipByteAt a5Ciphertext 0))
  , checkErr "protection/open-tampered-aad" .authenticationFailed
      (openPayload prim a5Keys 654360564 (a5Header ++ repeatByte 1 0) a5Ciphertext)
  , checkEq "control/seal-chacha-after" (okCrypto a5Ciphertext)
      (sealPayload prim a5Keys 654360564 a5Header a5Plaintext)
  , checkEq "control/open-chacha-after" (okCrypto a5Plaintext)
      (openPayload prim a5Keys 654360564 a5Header a5Ciphertext)
  ]

private def label249 : String := String.ofList (List.replicate 249 'a')
private def label250 : String := String.ofList (List.replicate 250 'a')
private def prk1 : Bytes :=
  hb "077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5"

/-- Adapter HKDF-Expand-Label output and UTF-8 label limits paired with valid controls. -/
def limitCases : List CheckCase :=
  let prim := QuicCrypto.primitives
  [ checkResultSize "expandLabel/zero-length" 0 (prim.hkdfExpandLabel prk1 "quic key" 0)
  , checkResultSize "expandLabel/max-8160" 8160 (prim.hkdfExpandLabel prk1 "quic key" 8160)
  , checkErr "expandLabel/reject-8161" .invalidOutputLength
      (prim.hkdfExpandLabel prk1 "quic key" 8161)
  , checkResultSize "expandLabel/249-byte-label" 16
      (prim.hkdfExpandLabel prk1 label249 16)
  , checkErr "expandLabel/reject-250-byte-label" .invalidOutputLength
      (prim.hkdfExpandLabel prk1 label250 16)
  , checkResultSize "expandLabel/control-after-reject" 16
      (prim.hkdfExpandLabel prk1 "quic key" 16)
  ]

def groups : List CheckGroup :=
  [ { name := "adapter/rfc9001-a1", cases := a1Cases }
  , { name := "adapter/rfc9001-a2", cases := a2Cases }
  , { name := "adapter/rfc9001-a5", cases := a5Cases }
  , { name := "adapter/header-malformed", cases := headerMalformedCases }
  , { name := "adapter/payload-malformed", cases := payloadMalformedCases }
  , { name := "adapter/limits", cases := limitCases }
  ]

end Adapter
end Vectors
end QuicCryptoCheck
