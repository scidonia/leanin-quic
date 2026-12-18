import Quic
import QuicCheck.Check
import QuicCheck.Vectors.Crypto

/-!
# Behavior contracts for `Quic.Keys`

Public-API contract scenarios for the RFC 9001 §5.1–§5.4 and §6 key schedule over the
deterministic pure-Lean primitives: Appendix A.1 Initial secrets, keys, IVs, and header-protection
keys from the example Destination Connection ID; Appendix A.1 and A.5 packet-key derivation; key
update on the A.5 secret preserving the header-protection key and algorithm; and malformed CID,
secret, primitive-output, and primitive-error inputs beside valid controls.
-/

namespace QuicCheck
namespace Contracts
namespace Keys

open Quic
open QuicCheck
open QuicCheck.TestCrypto

private def hb (s : String) : Bytes := hexBytes s

private def okBytes (b : Bytes) : Except CryptoError Bytes := .ok b
private def errBytes (e : CryptoError) : Except CryptoError Bytes := .error e
private def okKeyIv (k iv : Bytes) : Except CryptoError (Bytes × Bytes) := .ok (k, iv)
private def errKeyIv (e : CryptoError) : Except CryptoError (Bytes × Bytes) := .error e
private def okKeys (k : PacketKeys) : Except CryptoError PacketKeys := .ok k
private def errKeys (e : CryptoError) : Except CryptoError PacketKeys := .error e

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

private def a5Secret : Bytes :=
  hb "9ac312a7f877468ebe69422748ad00a15443f18203a07d6060f688f30f21632b"
private def a5Key : Bytes :=
  hb "c6d98ff3441c3fe1b2182094f69caa2ed4b716b65488960a7a984979fb23e1c8"
private def a5Iv : Bytes := hb "e0459b3474bdd0e44a41c144"
private def a5Hp : Bytes :=
  hb "25a282b9e82f06f21f488917a4fc8f1b73573685608597d0efcb076b0ab7a7a4"
private def a5Ku : Bytes :=
  hb "1223504755036d556342ee9361d253421a826c9ecdf3c7148684b36b714881f9"

private def clientInitialKeys : PacketKeys :=
  ⟨.aes128Gcm, a1ClientSecret, a1ClientKey, a1ClientIv, a1ClientHp⟩
private def serverInitialKeys : PacketKeys :=
  ⟨.aes128Gcm, a1ServerSecret, a1ServerKey, a1ServerIv, a1ServerHp⟩
private def a5Keys : PacketKeys :=
  ⟨.chacha20Poly1305, a5Secret, a5Key, a5Iv, a5Hp⟩

/-- Reference Initial packet keys for an arbitrary DCID, used for valid length controls. -/
private def expectedInitialKeys (dcid : Bytes) (dir : Direction) : PacketKeys :=
  let label := match dir with
    | .client => "client in"
    | .server => "server in"
  let secret := hkdfExpandLabelBytes (TestCrypto.hkdfExtract initialSalt dcid) label 32
  ⟨.aes128Gcm, secret,
    hkdfExpandLabelBytes secret "quic key" 16,
    hkdfExpandLabelBytes secret "quic iv" 12,
    hkdfExpandLabelBytes secret "quic hp" 16⟩

private def shortKeyPrimitives : CryptoPrimitives :=
  { testPrimitives with
    hkdfExpandLabel := fun secret label len =>
      if label = "quic key" then .ok (List.replicate (len - 1) 0)
      else testPrimitives.hkdfExpandLabel secret label len }

private def failingExpandPrimitives : CryptoPrimitives :=
  { testPrimitives with
    hkdfExpandLabel := fun secret label len =>
      if label = "quic key" then .error .invalidOutputLength
      else testPrimitives.hkdfExpandLabel secret label len }

/-- RFC 9001 Appendix A.1 Initial secrets and client/server key material, with the 20-byte CID
bound refused at 21 bytes beside valid 0-byte and 20-byte controls. -/
def initialCases : List CheckCase :=
  let emptyDcid : Bytes := []
  let maxDcid : Bytes := List.replicate 20 (0 : UInt8)
  [ checkEq "a1/initial-secret" (okBytes a1InitialSecret)
      (initialSecret testPrimitives a1Cid)
  , checkEq "a1/client-secret" (okBytes a1ClientSecret)
      (initialDirectionSecret testPrimitives a1Cid .client)
  , checkEq "a1/server-secret" (okBytes a1ServerSecret)
      (initialDirectionSecret testPrimitives a1Cid .server)
  , checkEq "a1/client-keys" (okKeys clientInitialKeys)
      (deriveInitialKeys testPrimitives a1Cid .client)
  , checkEq "a1/server-keys" (okKeys serverInitialKeys)
      (deriveInitialKeys testPrimitives a1Cid .server)
  , checkEq "cid/overlong-21-secret" (errBytes .invalidCidLength)
      (initialSecret testPrimitives (List.replicate 21 (0 : UInt8)))
  , checkEq "cid/overlong-21-keys" (errKeys .invalidCidLength)
      (deriveInitialKeys testPrimitives (List.replicate 21 (0 : UInt8)) .client)
  , checkEq "cid/control-empty-secret"
      (okBytes (TestCrypto.hkdfExtract initialSalt emptyDcid))
      (initialSecret testPrimitives emptyDcid)
  , checkEq "cid/control-empty-keys" (okKeys (expectedInitialKeys emptyDcid .client))
      (deriveInitialKeys testPrimitives emptyDcid .client)
  , checkEq "cid/control-20-secret"
      (okBytes (TestCrypto.hkdfExtract initialSalt maxDcid))
      (initialSecret testPrimitives maxDcid)
  , checkEq "cid/control-20-keys" (okKeys (expectedInitialKeys maxDcid .client))
      (deriveInitialKeys testPrimitives maxDcid .client)
  ]

/-- TLS-secret packet-key derivation for AES-128-GCM and ChaCha20-Poly1305, key update on the
A.5 secret, secret-length refusal, and primitive output/error surfacing beside valid controls. -/
def tlsSecretCases : List CheckCase :=
  let updated := updateKeys testPrimitives a5Keys
  let expectedUpdated : PacketKeys :=
    ⟨.chacha20Poly1305, a5Ku,
      hkdfExpandLabelBytes a5Ku "quic key" 32,
      hkdfExpandLabelBytes a5Ku "quic iv" 12,
      a5Hp⟩
  let shortSecret : Bytes := List.replicate 31 (0 : UInt8)
  [ checkEq "a1/client-key-iv" (okKeyIv a1ClientKey a1ClientIv)
      (deriveKeyIv testPrimitives .aes128Gcm a1ClientSecret)
  , checkEq "a1/client-keys" (okKeys clientInitialKeys)
      (derivePacketKeys testPrimitives .aes128Gcm a1ClientSecret)
  , checkEq "a1/server-keys" (okKeys serverInitialKeys)
      (derivePacketKeys testPrimitives .aes128Gcm a1ServerSecret)
  , checkEq "a5/key-iv" (okKeyIv a5Key a5Iv)
      (deriveKeyIv testPrimitives .chacha20Poly1305 a5Secret)
  , checkEq "a5/keys" (okKeys a5Keys)
      (derivePacketKeys testPrimitives .chacha20Poly1305 a5Secret)
  , checkEq "update/a.5-keys" (okKeys expectedUpdated) updated
  , checkEq "update/a.5-secret" (okBytes a5Ku)
      (match updated with | .ok keys => .ok keys.secret | .error e => .error e)
  , checkEq "update/a.5-hp-preserved" true
      (match updated with | .ok keys => keys.hpKey == a5Hp | .error _ => false)
  , checkEq "update/a.5-algorithm-preserved" true
      (match updated with
       | .ok keys => keys.algorithm == .chacha20Poly1305
       | .error _ => false)
  , checkEq "update/a.5-key-changed" false
      (match updated with | .ok keys => keys.key == a5Key | .error _ => true)
  , checkEq "update/a.5-iv-changed" false
      (match updated with | .ok keys => keys.iv == a5Iv | .error _ => true)
  -- Secret length: 31 bytes refused, 32-byte control accepted.
  , checkEq "secret/31-bytes-keyiv" (errKeyIv .invalidSecretLength)
      (deriveKeyIv testPrimitives .aes128Gcm shortSecret)
  , checkEq "secret/31-bytes-keys" (errKeys .invalidSecretLength)
      (derivePacketKeys testPrimitives .aes128Gcm shortSecret)
  , checkEq "secret/control-32-bytes-keyiv" (okKeyIv a1ClientKey a1ClientIv)
      (deriveKeyIv testPrimitives .aes128Gcm a1ClientSecret)
  , checkEq "secret/control-32-bytes-keys" (okKeys clientInitialKeys)
      (derivePacketKeys testPrimitives .aes128Gcm a1ClientSecret)
  -- Primitive output and error propagation surfaced as typed CryptoError values.
  , checkEq "primitive/short-key-keyiv" (errKeyIv .invalidKeyLength)
      (deriveKeyIv shortKeyPrimitives .aes128Gcm a1ClientSecret)
  , checkEq "primitive/short-key-keys" (errKeys .invalidKeyLength)
      (derivePacketKeys shortKeyPrimitives .aes128Gcm a1ClientSecret)
  , checkEq "primitive/error-keyiv" (errKeyIv .invalidOutputLength)
      (deriveKeyIv failingExpandPrimitives .aes128Gcm a1ClientSecret)
  , checkEq "primitive/error-keys" (errKeys .invalidOutputLength)
      (derivePacketKeys failingExpandPrimitives .aes128Gcm a1ClientSecret)
  -- Valid controls beside the fake primitives.
  , checkEq "primitive/control-keyiv" (okKeyIv a1ClientKey a1ClientIv)
      (deriveKeyIv testPrimitives .aes128Gcm a1ClientSecret)
  , checkEq "primitive/control-keys" (okKeys clientInitialKeys)
      (derivePacketKeys testPrimitives .aes128Gcm a1ClientSecret)
  ]

def groups : List CheckGroup :=
  [ { name := "contract/keys/initial", cases := initialCases }
  , { name := "contract/keys/tls-secret", cases := tlsSecretCases }
  ]

end Keys
end Contracts
end QuicCheck
