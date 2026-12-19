import Quic
import QuicCrypto
import Check
import Contracts.Support

/-!
# Concrete `Quic.CryptoPrimitives` adapter behavior

`QuicCrypto.primitives : Quic.CryptoPrimitives` supplies the concrete key schedule, packet
protection, AEAD, and header-mask primitives over `sc-crypto-ffi` v0.2.0. The RFC 9001
Appendix A.1, A.2, and A.5 vectors exercise it through `Quic.Keys` and `Quic.Protection`;
the malformed and limit inputs pair every refusal with valid controls before and after it in
the same group.
-/

namespace QuicCryptoCheck
namespace Contracts
namespace Adapter

open Quic
open QuicCryptoCheck.Contracts.Support

private def hb (s : String) : Bytes := hexBytes s

private def okBytes (b : Bytes) : Except CryptoError Bytes := .ok b
private def errBytes (e : CryptoError) : Except CryptoError Bytes := .error e
private def okKeys (k : PacketKeys) : Except CryptoError PacketKeys := .ok k
private def okProt (b : Bytes) : Except ProtectionError Bytes := .ok b
private def errProt (e : ProtectionError) : Except ProtectionError Bytes := .error e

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
private def a5Packet : Bytes :=
  hb "4cfe4189655e5cd55c41f69080575d7999c25a5bfb"
private def a5UnprotectedPacket : Bytes := a5Header ++ a5Ciphertext

private def directAesKey : Bytes := repeatByte 16 0
private def directAesNonce : Bytes := repeatByte 12 0
private def directAesPlaintext : Bytes := repeatByte 16 0
private def directAesSealed : Bytes :=
  hb "0388dace60b6a392f328c2b971b2fe78ab6e47d42cec13bdf53a67b21257bddf"

private def prk1 : Bytes :=
  hb "077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5"
private def label249 : String := String.ofList (List.replicate 249 'a')
private def label250 : String := String.ofList (List.replicate 250 'a')

private def a1Cases : List CheckCase :=
  let prim := QuicCrypto.primitives
  [ checkResultEq "a.1/extract/initial-secret" (okBytes a1InitialSecret)
      (prim.hkdfExtract initialSalt a1Cid)
  , checkResultEq "a.1/direction-secret/client" (okBytes a1ClientSecret)
      (initialDirectionSecret prim a1Cid .client)
  , checkResultEq "a.1/direction-secret/server" (okBytes a1ServerSecret)
      (initialDirectionSecret prim a1Cid .server)
  , checkEq "a.1/initial-keys/client" (okKeys clientInitialKeys)
      (deriveInitialKeys prim a1Cid .client)
  , checkEq "a.1/initial-keys/server" (okKeys serverInitialKeys)
      (deriveInitialKeys prim a1Cid .server)
  ]

private def a2Cases : List CheckCase :=
  let prim := QuicCrypto.primitives
  [ checkEq "a.2/sample" (okProt a2Sample)
      (headerProtectionSample 18 a2ProtectedPacket)
  , checkEq "a.2/mask" (okProt a2Mask)
      (computeHeaderMask prim clientInitialKeys 18 a2ProtectedPacket)
  , checkEq "a.2/apply-mask" (okProt a2ProtectedHeader)
      (applyHeaderMask 18 a2Mask a2Header)
  , checkEq "a.2/remove-mask" (okProt a2Header)
      (removeHeaderMask 18 a2Mask a2ProtectedHeader)
  , checkEq "a.2/apply-protection" (okProt a2ProtectedPacket)
      (applyHeaderProtection prim clientInitialKeys 18 a2Packet)
  , checkEq "a.2/remove-protection" (okProt a2Packet)
      (removeHeaderProtection prim clientInitialKeys 18 a2ProtectedPacket)
  , checkEq "a.2/roundtrip" (okProt a2Packet)
      (applyHeaderProtection prim clientInitialKeys 18 a2Packet
        >>= removeHeaderProtection prim clientInitialKeys 18)
  ]

private def a5Cases : List CheckCase :=
  let prim := QuicCrypto.primitives
  [ checkEq "a.5/derive-packet-keys" (okKeys a5Keys)
      (derivePacketKeys prim .chacha20Poly1305 a5Secret)
  , checkResultEq "a.5/nonce" (okBytes a5Nonce)
      (makeNonce a5Iv 654360564)
  , checkResultEq "a.5/seal" (okBytes a5Ciphertext)
      (sealPayload prim a5Keys 654360564 a5Header a5Plaintext)
  , checkResultEq "a.5/open" (okBytes a5Plaintext)
      (openPayload prim a5Keys 654360564 a5Header a5Ciphertext)
  , checkEq "a.5/update-keys" (okKeys a5UpdatedKeys)
      (updateKeys prim a5Keys)
  , checkEq "a.5/mask" (okProt a5Mask)
      (computeHeaderMask prim a5Keys 1 a5Packet)
  , checkEq "a.5/apply-mask" (okProt a5Packet)
      (applyHeaderMask 1 a5Mask a5UnprotectedPacket)
  , checkEq "a.5/remove-mask" (okProt a5UnprotectedPacket)
      (removeHeaderMask 1 a5Mask a5Packet)
  , checkEq "a.5/apply-protection" (okProt a5Packet)
      (applyHeaderProtection prim a5Keys 1 a5UnprotectedPacket)
  , checkEq "a.5/remove-protection" (okProt a5UnprotectedPacket)
      (removeHeaderProtection prim a5Keys 1 a5Packet)
  ]

def adapt1Cases : List CheckCase := a1Cases ++ a2Cases ++ a5Cases

private def badAesHp15 : Bytes := a1ClientHp.take 15
private def badAesHp17 : Bytes := a1ClientHp ++ repeatByte 1 0
private def badA5Hp31 : Bytes := a5Hp.take 31
private def badA5Hp33 : Bytes := a5Hp ++ repeatByte 1 0
private def badA2Sample15 : Bytes := a2Sample.take 15
private def badA2Sample17 : Bytes := a2Sample ++ repeatByte 1 0
private def badA5Sample15 : Bytes := a5Sample.take 15
private def badA5Sample17 : Bytes := a5Sample ++ repeatByte 1 0

private def headerMaskCases : List CheckCase :=
  let prim := QuicCrypto.primitives
  let badA5Keys : PacketKeys := { a5Keys with hpKey := a5Hp.take 31 }
  [ checkResultEq "header/aes128/control" (okBytes a2Mask)
      (prim.headerMask .aes128Gcm a1ClientHp a2Sample)
  , checkEq "header/aes128/control-length" (some 5)
      (resultLength (prim.headerMask .aes128Gcm a1ClientHp a2Sample))
  , checkResultEq "header/chacha20/control" (okBytes a5Mask)
      (prim.headerMask .chacha20Poly1305 a5Hp a5Sample)
  , checkEq "header/chacha20/control-length" (some 5)
      (resultLength (prim.headerMask .chacha20Poly1305 a5Hp a5Sample))
  , checkResultEq "header/aes128/hp-key-15" (errBytes .invalidHpKeyLength)
      (prim.headerMask .aes128Gcm badAesHp15 a2Sample)
  , checkResultEq "header/aes128/hp-key-17" (errBytes .invalidHpKeyLength)
      (prim.headerMask .aes128Gcm badAesHp17 a2Sample)
  , checkResultEq "header/chacha20/hp-key-31" (errBytes .invalidHpKeyLength)
      (prim.headerMask .chacha20Poly1305 badA5Hp31 a5Sample)
  , checkResultEq "header/chacha20/hp-key-33" (errBytes .invalidHpKeyLength)
      (prim.headerMask .chacha20Poly1305 badA5Hp33 a5Sample)
  , checkResultEq "header/aes128/sample-15" (errBytes .invalidSampleLength)
      (prim.headerMask .aes128Gcm a1ClientHp badA2Sample15)
  , checkResultEq "header/aes128/sample-17" (errBytes .invalidSampleLength)
      (prim.headerMask .aes128Gcm a1ClientHp badA2Sample17)
  , checkResultEq "header/chacha20/sample-15" (errBytes .invalidSampleLength)
      (prim.headerMask .chacha20Poly1305 a5Hp badA5Sample15)
  , checkResultEq "header/chacha20/sample-17" (errBytes .invalidSampleLength)
      (prim.headerMask .chacha20Poly1305 a5Hp badA5Sample17)
  , checkResultEq "header/aes128/precedence-key-before-sample"
      (errBytes .invalidHpKeyLength)
      (prim.headerMask .aes128Gcm badAesHp15 badA2Sample15)
  , checkEq "header/protection/control-mask" (okProt a5Mask)
      (computeHeaderMask prim a5Keys 1 a5Packet)
  , checkEq "header/protection/control-apply" (okProt a5Packet)
      (applyHeaderProtection prim a5Keys 1 a5UnprotectedPacket)
  , checkEq "header/protection/bad-hp-key-mask"
      (errProt (.crypto .invalidHpKeyLength))
      (computeHeaderMask prim badA5Keys 1 a5Packet)
  , checkEq "header/protection/bad-hp-key-apply"
      (errProt (.crypto .invalidHpKeyLength))
      (applyHeaderProtection prim badA5Keys 1 a5UnprotectedPacket)
  , checkResultEq "header/aes128/control-after" (okBytes a2Mask)
      (prim.headerMask .aes128Gcm a1ClientHp a2Sample)
  , checkResultEq "header/chacha20/control-after" (okBytes a5Mask)
      (prim.headerMask .chacha20Poly1305 a5Hp a5Sample)
  ]

private def directAeadCases : List CheckCase :=
  let prim := QuicCrypto.primitives
  let chachaKey31 := a5Key.take 31
  let chachaKey33 := a5Key ++ repeatByte 1 0
  let aesKey15 := directAesKey.take 15
  let aesKey17 := directAesKey ++ repeatByte 1 0
  let chachaNonce11 := a5Nonce.take 11
  let chachaNonce13 := a5Nonce ++ repeatByte 1 0
  let aesNonce11 := directAesNonce.take 11
  let aesNonce13 := directAesNonce ++ repeatByte 1 0
  [ checkResultEq "aead-direct/chacha20/control-seal" (okBytes a5Ciphertext)
      (prim.aeadSeal .chacha20Poly1305 a5Key a5Nonce a5Header a5Plaintext)
  , checkResultEq "aead-direct/chacha20/control-open" (okBytes a5Plaintext)
      (prim.aeadOpen .chacha20Poly1305 a5Key a5Nonce a5Header a5Ciphertext)
  , checkResultEq "aead-direct/aes128/control-seal" (okBytes directAesSealed)
      (prim.aeadSeal .aes128Gcm directAesKey directAesNonce [] directAesPlaintext)
  , checkResultEq "aead-direct/aes128/control-open" (okBytes directAesPlaintext)
      (prim.aeadOpen .aes128Gcm directAesKey directAesNonce [] directAesSealed)
  , checkResultEq "aead-direct/chacha20/seal-key-31" (errBytes .invalidKeyLength)
      (prim.aeadSeal .chacha20Poly1305 chachaKey31 a5Nonce a5Header a5Plaintext)
  , checkResultEq "aead-direct/chacha20/seal-key-33" (errBytes .invalidKeyLength)
      (prim.aeadSeal .chacha20Poly1305 chachaKey33 a5Nonce a5Header a5Plaintext)
  , checkResultEq "aead-direct/chacha20/open-key-31" (errBytes .invalidKeyLength)
      (prim.aeadOpen .chacha20Poly1305 chachaKey31 a5Nonce a5Header a5Ciphertext)
  , checkResultEq "aead-direct/chacha20/open-key-33" (errBytes .invalidKeyLength)
      (prim.aeadOpen .chacha20Poly1305 chachaKey33 a5Nonce a5Header a5Ciphertext)
  , checkResultEq "aead-direct/aes128/seal-key-15" (errBytes .invalidKeyLength)
      (prim.aeadSeal .aes128Gcm aesKey15 directAesNonce [] directAesPlaintext)
  , checkResultEq "aead-direct/aes128/seal-key-17" (errBytes .invalidKeyLength)
      (prim.aeadSeal .aes128Gcm aesKey17 directAesNonce [] directAesPlaintext)
  , checkResultEq "aead-direct/aes128/open-key-15" (errBytes .invalidKeyLength)
      (prim.aeadOpen .aes128Gcm aesKey15 directAesNonce [] directAesSealed)
  , checkResultEq "aead-direct/aes128/open-key-17" (errBytes .invalidKeyLength)
      (prim.aeadOpen .aes128Gcm aesKey17 directAesNonce [] directAesSealed)
  , checkResultEq "aead-direct/chacha20/seal-nonce-11" (errBytes .invalidIvLength)
      (prim.aeadSeal .chacha20Poly1305 a5Key chachaNonce11 a5Header a5Plaintext)
  , checkResultEq "aead-direct/chacha20/seal-nonce-13" (errBytes .invalidIvLength)
      (prim.aeadSeal .chacha20Poly1305 a5Key chachaNonce13 a5Header a5Plaintext)
  , checkResultEq "aead-direct/chacha20/open-nonce-11" (errBytes .invalidIvLength)
      (prim.aeadOpen .chacha20Poly1305 a5Key chachaNonce11 a5Header a5Ciphertext)
  , checkResultEq "aead-direct/chacha20/open-nonce-13" (errBytes .invalidIvLength)
      (prim.aeadOpen .chacha20Poly1305 a5Key chachaNonce13 a5Header a5Ciphertext)
  , checkResultEq "aead-direct/aes128/seal-nonce-11" (errBytes .invalidIvLength)
      (prim.aeadSeal .aes128Gcm directAesKey aesNonce11 [] directAesPlaintext)
  , checkResultEq "aead-direct/aes128/seal-nonce-13" (errBytes .invalidIvLength)
      (prim.aeadSeal .aes128Gcm directAesKey aesNonce13 [] directAesPlaintext)
  , checkResultEq "aead-direct/aes128/open-nonce-11" (errBytes .invalidIvLength)
      (prim.aeadOpen .aes128Gcm directAesKey aesNonce11 [] directAesSealed)
  , checkResultEq "aead-direct/aes128/open-nonce-13" (errBytes .invalidIvLength)
      (prim.aeadOpen .aes128Gcm directAesKey aesNonce13 [] directAesSealed)
  , checkResultEq "aead-direct/chacha20/open-empty"
      (errBytes .authenticationFailed)
      (prim.aeadOpen .chacha20Poly1305 a5Key a5Nonce a5Header [])
  , checkResultEq "aead-direct/chacha20/open-truncated-15"
      (errBytes .authenticationFailed)
      (prim.aeadOpen .chacha20Poly1305 a5Key a5Nonce a5Header
        (a5Ciphertext.take 15))
  , checkResultEq "aead-direct/chacha20/open-flipped-tag"
      (errBytes .authenticationFailed)
      (prim.aeadOpen .chacha20Poly1305 a5Key a5Nonce a5Header
        (flipByteAt a5Ciphertext (a5Ciphertext.length - 1)))
  , checkResultEq "aead-direct/chacha20/open-flipped-ciphertext"
      (errBytes .authenticationFailed)
      (prim.aeadOpen .chacha20Poly1305 a5Key a5Nonce a5Header
        (flipByteAt a5Ciphertext 0))
  , checkResultEq "aead-direct/chacha20/open-altered-aad"
      (errBytes .authenticationFailed)
      (prim.aeadOpen .chacha20Poly1305 a5Key a5Nonce (flipByteAt a5Header 0)
        a5Ciphertext)
  , checkResultEq "aead-direct/aes128/open-truncated-15"
      (errBytes .authenticationFailed)
      (prim.aeadOpen .aes128Gcm directAesKey directAesNonce []
        (directAesSealed.take 15))
  , checkResultEq "aead-direct/chacha20/control-seal-after"
      (okBytes a5Ciphertext)
      (prim.aeadSeal .chacha20Poly1305 a5Key a5Nonce a5Header a5Plaintext)
  , checkResultEq "aead-direct/chacha20/control-open-after"
      (okBytes a5Plaintext)
      (prim.aeadOpen .chacha20Poly1305 a5Key a5Nonce a5Header a5Ciphertext)
  , checkResultEq "aead-direct/aes128/control-seal-after"
      (okBytes directAesSealed)
      (prim.aeadSeal .aes128Gcm directAesKey directAesNonce [] directAesPlaintext)
  , checkResultEq "aead-direct/aes128/control-open-after"
      (okBytes directAesPlaintext)
      (prim.aeadOpen .aes128Gcm directAesKey directAesNonce [] directAesSealed)
  ]

private def payloadCases : List CheckCase :=
  let prim := QuicCrypto.primitives
  let aesAad : Bytes := [0x01, 0x02]
  let aesPlaintext : Bytes := [0x03, 0x04, 0x05]
  let sealed : Except CryptoError Bytes :=
    sealPayload prim clientInitialKeys 2 aesAad aesPlaintext
  let aesCiphertext : Bytes :=
    match sealed with
    | .ok ct => ct
    | .error _ => []
  let opened : Except CryptoError Bytes :=
    match sealed with
    | .ok ct => openPayload prim clientInitialKeys 2 aesAad ct
    | .error e => .error e
  let aesKey15 : PacketKeys :=
    { clientInitialKeys with key := clientInitialKeys.key.take 15 }
  let aesKey17 : PacketKeys :=
    { clientInitialKeys with key := clientInitialKeys.key ++ repeatByte 1 0 }
  let a5Key31 : PacketKeys := { a5Keys with key := a5Keys.key.take 31 }
  let aesIv11 : PacketKeys :=
    { clientInitialKeys with iv := clientInitialKeys.iv.take 11 }
  let a5Iv11 : PacketKeys := { a5Keys with iv := a5Keys.iv.take 11 }
  [ checkResultEq "protection/control-seal-a5" (okBytes a5Ciphertext)
      (sealPayload prim a5Keys 654360564 a5Header a5Plaintext)
  , checkResultEq "protection/control-open-a5" (okBytes a5Plaintext)
      (openPayload prim a5Keys 654360564 a5Header a5Ciphertext)
  , checkEq "protection/roundtrip-aes/seal-length" (some 19) (resultLength sealed)
  , checkResultEq "protection/roundtrip-aes/open" (okBytes aesPlaintext) opened
  , checkResultEq "protection/seal-aes-key-15" (errBytes .invalidKeyLength)
      (sealPayload prim aesKey15 2 aesAad aesPlaintext)
  , checkResultEq "protection/seal-aes-key-17" (errBytes .invalidKeyLength)
      (sealPayload prim aesKey17 2 aesAad aesPlaintext)
  , checkResultEq "protection/open-aes-key-15" (errBytes .invalidKeyLength)
      (openPayload prim aesKey15 2 aesAad aesCiphertext)
  , checkResultEq "protection/open-aes-key-17" (errBytes .invalidKeyLength)
      (openPayload prim aesKey17 2 aesAad aesCiphertext)
  , checkResultEq "protection/seal-chacha20-key-31" (errBytes .invalidKeyLength)
      (sealPayload prim a5Key31 654360564 a5Header a5Plaintext)
  , checkResultEq "protection/seal-aes-iv-11" (errBytes .invalidIvLength)
      (sealPayload prim aesIv11 2 aesAad aesPlaintext)
  , checkResultEq "protection/open-aes-iv-11" (errBytes .invalidIvLength)
      (openPayload prim aesIv11 2 aesAad aesCiphertext)
  , checkResultEq "protection/seal-chacha20-iv-11" (errBytes .invalidIvLength)
      (sealPayload prim a5Iv11 654360564 a5Header a5Plaintext)
  , checkResultEq "protection/open-chacha20-iv-11" (errBytes .invalidIvLength)
      (openPayload prim a5Iv11 654360564 a5Header a5Ciphertext)
  , checkResultEq "protection/open-truncated-15"
      (errBytes .authenticationFailed)
      (openPayload prim a5Keys 654360564 a5Header (a5Ciphertext.take 15))
  , checkResultEq "protection/open-flipped-tag"
      (errBytes .authenticationFailed)
      (openPayload prim a5Keys 654360564 a5Header
        (flipByteAt a5Ciphertext (a5Ciphertext.length - 1)))
  , checkResultEq "protection/open-flipped-ciphertext"
      (errBytes .authenticationFailed)
      (openPayload prim a5Keys 654360564 a5Header (flipByteAt a5Ciphertext 0))
  , checkResultEq "protection/open-altered-aad"
      (errBytes .authenticationFailed)
      (openPayload prim a5Keys 654360564 (flipByteAt a5Header 0) a5Ciphertext)
  , checkResultEq "protection/control-seal-a5-after" (okBytes a5Ciphertext)
      (sealPayload prim a5Keys 654360564 a5Header a5Plaintext)
  , checkResultEq "protection/control-open-a5-after" (okBytes a5Plaintext)
      (openPayload prim a5Keys 654360564 a5Header a5Ciphertext)
  , checkResultEq "protection/roundtrip-aes/open-after"
      (okBytes aesPlaintext) opened
  ]

private def limitCases : List CheckCase :=
  let prim := QuicCrypto.primitives
  [ checkEq "hkdf-label/control-before-length" (some 16)
      (resultLength (prim.hkdfExpandLabel prk1 "quic key" 16))
  , checkResultEq "hkdf-label/zero-length" (okBytes [])
      (prim.hkdfExpandLabel prk1 "quic key" 0)
  , checkEq "hkdf-label/max-8160-length" (some 8160)
      (resultLength (prim.hkdfExpandLabel prk1 "quic key" 8160))
  , checkResultEq "hkdf-label/reject-8161" (errBytes .invalidOutputLength)
      (prim.hkdfExpandLabel prk1 "quic key" 8161)
  , checkEq "hkdf-label/249-byte-label-length" (some 16)
      (resultLength (prim.hkdfExpandLabel prk1 label249 16))
  , checkResultEq "hkdf-label/reject-250-byte-label"
      (errBytes .invalidOutputLength)
      (prim.hkdfExpandLabel prk1 label250 16)
  , checkEq "hkdf-label/control-after-length" (some 16)
      (resultLength (prim.hkdfExpandLabel prk1 "quic key" 16))
  ]

def adapt2Cases : List CheckCase :=
  headerMaskCases ++ directAeadCases ++ payloadCases ++ limitCases

def groups : List CheckGroup :=
  [ { name := "contract/adapt1", cases := adapt1Cases }
  , { name := "contract/adapt2", cases := adapt2Cases }
  ]

end Adapter
end Contracts
end QuicCryptoCheck
