import QuicCheck.Vectors.Crypto
import QuicCheck.Check

/-!
# Key-schedule check vectors

Public `Quic.Keys` and `Quic.Crypto` checks over the deterministic pure-Lean
`QuicCheck.TestCrypto.testPrimitives`: RFC 9001 Appendix A.1 Initial secrets and client/server
Initial key/IV/hp vectors, Appendix A.5 key-update vectors, algorithm metadata, nonce
construction, and malformed CID, secret, primitive-output, and primitive-error cases paired
with valid controls in the same groups.
-/

namespace QuicCheck
namespace Vectors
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

private def a1InitialSalt : Bytes := hb "38762cf7f55934b34d179ae6a4c80cadccbb7f0a"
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
private def a5Nonce : Bytes := hb "e0459b3474bdd0e46d417eb0"

private def clientInitialKeys : PacketKeys :=
  ⟨.aes128Gcm, a1ClientSecret, a1ClientKey, a1ClientIv, a1ClientHp⟩
private def serverInitialKeys : PacketKeys :=
  ⟨.aes128Gcm, a1ServerSecret, a1ServerKey, a1ServerIv, a1ServerHp⟩
private def a5Keys : PacketKeys :=
  ⟨.chacha20Poly1305, a5Secret, a5Key, a5Iv, a5Hp⟩

private def shortKeyPrimitives : CryptoPrimitives :=
  { testPrimitives with
    hkdfExpandLabel := fun secret label len =>
      if label = "quic key" then .ok (List.replicate (len - 1) 0)
      else testPrimitives.hkdfExpandLabel secret label len }

private def shortIvPrimitives : CryptoPrimitives :=
  { testPrimitives with
    hkdfExpandLabel := fun secret label len =>
      if label = "quic iv" then .ok (List.replicate (len - 1) 0)
      else testPrimitives.hkdfExpandLabel secret label len }

private def shortHpPrimitives : CryptoPrimitives :=
  { testPrimitives with
    hkdfExpandLabel := fun secret label len =>
      if label = "quic hp" then .ok (List.replicate (len - 1) 0)
      else testPrimitives.hkdfExpandLabel secret label len }

private def shortKuPrimitives : CryptoPrimitives :=
  { testPrimitives with
    hkdfExpandLabel := fun secret label len =>
      if label = "quic ku" then .ok (List.replicate (len - 1) 0)
      else testPrimitives.hkdfExpandLabel secret label len }

private def failingExpandPrimitives : CryptoPrimitives :=
  { testPrimitives with
    hkdfExpandLabel := fun secret label len =>
      if label = "quic key" then .error .invalidOutputLength
      else testPrimitives.hkdfExpandLabel secret label len }

private def failingExtractPrimitives : CryptoPrimitives :=
  { testPrimitives with
    hkdfExtract := fun _ _ => .error .invalidOutputLength }

private def shortExtractPrimitives : CryptoPrimitives :=
  { testPrimitives with
    hkdfExtract := fun _ _ => .ok (List.replicate (secretLength - 1) (0 : UInt8)) }

private def longExtractPrimitives : CryptoPrimitives :=
  { testPrimitives with
    hkdfExtract := fun _ _ => .ok (List.replicate (secretLength + 1) (0 : UInt8)) }

private def shortDirectionExpandPrimitives : CryptoPrimitives :=
  { testPrimitives with
    hkdfExpandLabel := fun secret label len =>
      if label = "client in" ∨ label = "server in" then
        .ok (List.replicate (len - 1) (0 : UInt8))
      else testPrimitives.hkdfExpandLabel secret label len }

private def longDirectionExpandPrimitives : CryptoPrimitives :=
  { testPrimitives with
    hkdfExpandLabel := fun secret label len =>
      if label = "client in" ∨ label = "server in" then
        .ok (List.replicate (len + 1) (0 : UInt8))
      else testPrimitives.hkdfExpandLabel secret label len }

/-- Public algorithm metadata and nonce construction. -/
def algorithmCases : List CheckCase :=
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
  -- A.5 nonce and left-zero-padded small packet numbers.
  , checkEq "nonce/a.5" (okBytes a5Nonce) (makeNonce a5Iv 654360564)
  , checkEq "nonce/zero-iv-pn-1" (okBytes [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])
      (makeNonce (List.replicate 12 (0 : UInt8)) 1)
  , checkEq "nonce/zero-iv-pn-0" (okBytes (List.replicate 12 (0 : UInt8)))
      (makeNonce (List.replicate 12 (0 : UInt8)) 0)
  -- Malformed nonce inputs paired with valid controls.
  , checkEq "nonce/short-iv-7" (errBytes .invalidIvLength)
      (makeNonce (List.replicate 7 (0 : UInt8)) 1)
  , checkEq "nonce/control-iv-8" (okBytes [0, 0, 0, 0, 0, 0, 0, 1])
      (makeNonce (List.replicate 8 (0 : UInt8)) 1)
  , checkEq "nonce/pn-at-2^62" (errBytes .invalidPacketNumber)
      (makeNonce a5Iv (2 ^ 62))
  , checkEq "nonce/control-pn-2^62-1"
      (okBytes (nonceBytes a5Iv (2 ^ 62 - 1)))
      (makeNonce a5Iv (2 ^ 62 - 1))
  ]

/-- Initial secret, direction secret, and Initial key derivation with RFC 9001 A.1 vectors. -/
def initialCases : List CheckCase :=
  [ checkEq "initial-secret" (okBytes a1InitialSecret)
      (initialSecret testPrimitives a1Cid)
  , checkEq "client-secret" (okBytes a1ClientSecret)
      (initialDirectionSecret testPrimitives a1Cid .client)
  , checkEq "server-secret" (okBytes a1ServerSecret)
      (initialDirectionSecret testPrimitives a1Cid .server)
  , checkEq "client-keys" (okKeys clientInitialKeys)
      (deriveInitialKeys testPrimitives a1Cid .client)
  , checkEq "server-keys" (okKeys serverInitialKeys)
      (deriveInitialKeys testPrimitives a1Cid .server)
  -- CID length bounds: 21 bytes refused, 0 and 20 bytes accepted.
  , checkEq "cid/overlong-21" (errBytes .invalidCidLength)
      (initialSecret testPrimitives (List.replicate 21 (0 : UInt8)))
  , checkEq "cid/control-empty"
      (okBytes (TestCrypto.hkdfExtract initialSalt []))
      (initialSecret testPrimitives [])
  , checkEq "cid/control-20"
      (okBytes (TestCrypto.hkdfExtract initialSalt (List.replicate 20 (0 : UInt8))))
      (initialSecret testPrimitives (List.replicate 20 (0 : UInt8)))
  , checkEq "cid/overlong-refused-by-keys" (errKeys .invalidCidLength)
      (deriveInitialKeys testPrimitives (List.replicate 21 (0 : UInt8)) .client)
  -- Primitive error propagated unchanged.
  , checkEq "extract/error-propagates" (errBytes .invalidOutputLength)
      (initialSecret failingExtractPrimitives a1Cid)
  -- Valid control beside the propagation case.
  , checkEq "extract/control-valid" (okBytes a1InitialSecret)
      (initialSecret testPrimitives a1Cid)
  -- Malformed HKDF-Extract output lengths paired with valid controls.
  , checkEq "extract/short-secret" (errBytes .invalidSecretLength)
      (initialSecret shortExtractPrimitives a1Cid)
  , checkEq "extract/long-secret" (errBytes .invalidSecretLength)
      (initialSecret longExtractPrimitives a1Cid)
  , checkEq "extract/short-secret-keys" (errKeys .invalidSecretLength)
      (deriveInitialKeys shortExtractPrimitives a1Cid .client)
  , checkEq "extract/long-secret-keys" (errKeys .invalidSecretLength)
      (deriveInitialKeys longExtractPrimitives a1Cid .client)
  , checkEq "extract/control-secret" (okBytes a1InitialSecret)
      (initialSecret testPrimitives a1Cid)
  , checkEq "extract/control-keys" (okKeys clientInitialKeys)
      (deriveInitialKeys testPrimitives a1Cid .client)
  -- Malformed HKDF-Expand-Label direction outputs paired with valid controls.
  , checkEq "expand/client-short" (errBytes .invalidSecretLength)
      (initialDirectionSecret shortDirectionExpandPrimitives a1Cid .client)
  , checkEq "expand/client-long" (errBytes .invalidSecretLength)
      (initialDirectionSecret longDirectionExpandPrimitives a1Cid .client)
  , checkEq "expand/server-short" (errBytes .invalidSecretLength)
      (initialDirectionSecret shortDirectionExpandPrimitives a1Cid .server)
  , checkEq "expand/server-long" (errBytes .invalidSecretLength)
      (initialDirectionSecret longDirectionExpandPrimitives a1Cid .server)
  , checkEq "expand/client-short-keys" (errKeys .invalidSecretLength)
      (deriveInitialKeys shortDirectionExpandPrimitives a1Cid .client)
  , checkEq "expand/client-long-keys" (errKeys .invalidSecretLength)
      (deriveInitialKeys longDirectionExpandPrimitives a1Cid .client)
  , checkEq "expand/server-short-keys" (errKeys .invalidSecretLength)
      (deriveInitialKeys shortDirectionExpandPrimitives a1Cid .server)
  , checkEq "expand/server-long-keys" (errKeys .invalidSecretLength)
      (deriveInitialKeys longDirectionExpandPrimitives a1Cid .server)
  , checkEq "expand/control-client" (okBytes a1ClientSecret)
      (initialDirectionSecret testPrimitives a1Cid .client)
  , checkEq "expand/control-server" (okBytes a1ServerSecret)
      (initialDirectionSecret testPrimitives a1Cid .server)
  , checkEq "expand/control-client-keys" (okKeys clientInitialKeys)
      (deriveInitialKeys testPrimitives a1Cid .client)
  , checkEq "expand/control-server-keys" (okKeys serverInitialKeys)
      (deriveInitialKeys testPrimitives a1Cid .server)
  ]

/-- TLS-secret key/IV/hp derivation and malformed secret/primitive-output cases. -/
def tlsSecretCases : List CheckCase :=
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
  -- Wrong secret lengths are refused.
  , checkEq "secret/31-bytes-keyiv" (errKeyIv .invalidSecretLength)
      (deriveKeyIv testPrimitives .aes128Gcm (List.replicate 31 (0 : UInt8)))
  , checkEq "secret/31-bytes-keys" (errKeys .invalidSecretLength)
      (derivePacketKeys testPrimitives .aes128Gcm (List.replicate 31 (0 : UInt8)))
  , checkEq "secret/control-32-bytes-keyiv" (okKeyIv a1ClientKey a1ClientIv)
      (deriveKeyIv testPrimitives .aes128Gcm a1ClientSecret)
  -- Wrong primitive output lengths are surfaced with typed errors.
  , checkEq "primitive/short-key" (errKeyIv .invalidKeyLength)
      (deriveKeyIv shortKeyPrimitives .aes128Gcm a1ClientSecret)
  , checkEq "primitive/short-iv" (errKeyIv .invalidIvLength)
      (deriveKeyIv shortIvPrimitives .aes128Gcm a1ClientSecret)
  , checkEq "primitive/short-hp" (errKeys .invalidHpKeyLength)
      (derivePacketKeys shortHpPrimitives .aes128Gcm a1ClientSecret)
  -- Primitive errors propagate unchanged.
  , checkEq "primitive/error-propagates" (errKeyIv .invalidOutputLength)
      (deriveKeyIv failingExpandPrimitives .aes128Gcm a1ClientSecret)
  , checkEq "primitive/error-propagates-keys" (errKeys .invalidOutputLength)
      (derivePacketKeys failingExpandPrimitives .aes128Gcm a1ClientSecret)
  -- Valid controls beside the malformed cases.
  , checkEq "primitive/control-key-iv" (okKeyIv a1ClientKey a1ClientIv)
      (deriveKeyIv testPrimitives .aes128Gcm a1ClientSecret)
  , checkEq "primitive/control-keys" (okKeys clientInitialKeys)
      (derivePacketKeys testPrimitives .aes128Gcm a1ClientSecret)
  ]

/-- `updateKeys` derives `quic ku`, preserves the hp key and algorithm, and refuses malformed
secrets and primitive errors. -/
def updateCases : List CheckCase :=
  let updated := updateKeys testPrimitives a5Keys
  let expectedUpdated : PacketKeys :=
    ⟨.chacha20Poly1305, a5Ku,
      TestCrypto.hkdfExpandLabelBytes a5Ku "quic key" 32,
      TestCrypto.hkdfExpandLabelBytes a5Ku "quic iv" 12,
      a5Hp⟩
  [ checkEq "a.5-updated-keys" (okKeys expectedUpdated) updated
  , checkEq "a.5-updated-secret" (okBytes a5Ku)
      (match updated with | .ok keys => .ok keys.secret | .error e => .error e)
  , checkEq "a.5-hp-preserved"
      (match updated with | .ok keys => keys.hpKey == a5Hp | .error _ => false) true
  , checkEq "a.5-algorithm-preserved"
      (match updated with | .ok keys => keys.algorithm == .chacha20Poly1305 | .error _ => false)
      true
  , checkEq "a.5-key-changed"
      (match updated with | .ok keys => keys.key == a5Key | .error _ => true) false
  , checkEq "a.5-iv-changed"
      (match updated with | .ok keys => keys.iv == a5Iv | .error _ => true) false
  , checkEq "a.1-update-preserves-hp-and-algorithm"
      (match updateKeys testPrimitives clientInitialKeys with
       | .ok keys => keys.hpKey == a1ClientHp && keys.algorithm == .aes128Gcm
       | .error _ => false)
      true
  -- Malformed `quic ku` secret length and primitive error, paired with a valid control.
  , checkEq "ku/short-secret" (errKeys .invalidSecretLength)
      (updateKeys shortKuPrimitives a5Keys)
  , checkEq "ku/error-propagates" (errKeys .invalidOutputLength)
      (updateKeys failingExpandPrimitives a5Keys)
  , checkEq "ku/control-valid" (okKeys expectedUpdated)
      (updateKeys testPrimitives a5Keys)
  ]

def groups : List CheckGroup :=
  [ { name := "keys/algorithm", cases := algorithmCases }
  , { name := "keys/initial", cases := initialCases }
  , { name := "keys/tls-secret", cases := tlsSecretCases }
  , { name := "keys/update", cases := updateCases }
  ]

end Keys
end Vectors
end QuicCheck
