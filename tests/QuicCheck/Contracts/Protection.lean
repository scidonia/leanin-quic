import Quic
import QuicCheck.Check
import QuicCheck.Vectors.Crypto

/-!
# Behavior contracts for `Quic.Protection`

Public-API contract scenarios for payload sealing and opening, header protection, and send-side
key phases and usage limits over the deterministic pure-Lean primitives: AES-128-GCM and
ChaCha20-Poly1305 payload round-trips with exact associated data and tamper, key, IV, and
short-ciphertext refusals; header-protection round-trips across long and short header forms and
1–4 byte packet-number fields beside the RFC 9001 Appendix A.2 and A.5 vectors and malformed
inputs; and the confidentiality, key-update, and integrity limits.
-/

namespace QuicCheck
namespace Contracts
namespace Protection

open Quic
open QuicCheck
open QuicCheck.TestCrypto

private def hb (s : String) : Bytes := hexBytes s

private def okBytes (b : Bytes) : Except ProtectionError Bytes := .ok b
private def errBytes (e : ProtectionError) : Except ProtectionError Bytes := .error e
private def okCrypto (b : Bytes) : Except CryptoError Bytes := .ok b
private def errCrypto (e : CryptoError) : Except CryptoError Bytes := .error e
private def okSend (p : Bytes × PacketSendState) :
    Except ProtectionError (Bytes × PacketSendState) := .ok p
private def errSend (e : ProtectionError) :
    Except ProtectionError (Bytes × PacketSendState) := .error e
private def okIntegrity (s : IntegrityState) :
    Except ProtectionError IntegrityState := .ok s
private def errIntegrity (e : ProtectionError) :
    Except ProtectionError IntegrityState := .error e

private def a1ClientSecret : Bytes :=
  hb "c00cf151ca5be075ed0ebfb5c80323c42d6b7db67881289af4008f1f6c357aea"
private def a1ClientKey : Bytes := hb "1f369613dd76d5467730efcbe3b1a22d"
private def a1ClientIv : Bytes := hb "fa044b2f42a3fd3b46fb255c"
private def a1ClientHp : Bytes := hb "9f50449e04a0e810283a1e9933adedd2"

private def clientInitialKeys : PacketKeys :=
  ⟨.aes128Gcm, a1ClientSecret, a1ClientKey, a1ClientIv, a1ClientHp⟩

private def a5Secret : Bytes :=
  hb "9ac312a7f877468ebe69422748ad00a15443f18203a07d6060f688f30f21632b"
private def a5Key : Bytes :=
  hb "c6d98ff3441c3fe1b2182094f69caa2ed4b716b65488960a7a984979fb23e1c8"
private def a5Iv : Bytes := hb "e0459b3474bdd0e44a41c144"
private def a5Hp : Bytes :=
  hb "25a282b9e82f06f21f488917a4fc8f1b73573685608597d0efcb076b0ab7a7a4"
private def a5Keys : PacketKeys :=
  ⟨.chacha20Poly1305, a5Secret, a5Key, a5Iv, a5Hp⟩

private def a2Header : Bytes :=
  hb "c300000001088394c8f03e5157080000449e00000002"
private def a2Sample : Bytes := hb "d1b1c98dd7689fb8ec11d242b123dc9b"
private def a2Mask : Bytes := hb "437b9aec36"
private def a2ProtectedHeader : Bytes :=
  hb "c000000001088394c8f03e5157080000449e7b9aec34"
private def a2Packet : Bytes :=
  hb "c000000001088394c8f03e5157080000449e7b9aec34d1b1c98dd7689fb8ec11d242b123dc9bd8bab936b47d92ec356c0bab7df5976d27cd449f63300099f3991c260ec4c60d17b31f8429157bb35a1282a643a8d2262cad67500cadb8e7378c8eb7539ec4d4905fed1bee1fc8aafba17c750e2c7ace01e6005f80fcb7df621230c83711b39343fa028cea7f7fb5ff89eac2308249a02252155e2347b63d58c5457afd84d05dfffdb20392844ae812154682e9cf012f9021a6f0be17ddd0c2084dce25ff9b06cde535d0f920a2db1bf362c23e596d11a4f5a6cf3948838a3aec4e15daf8500a6ef69ec4e3feb6b1d98e610ac8b7ec3faf6ad760b7bad1db4ba3485e8a94dc250ae3fdb41ed15fb6a8e5eba0fc3dd60bc8e30c5c4287e53805db059ae0648db2f64264ed5e39be2e20d82df566da8dd5998ccabdae053060ae6c7b4378e846d29f37ed7b4ea9ec5d82e7961b7f25a9323851f681d582363aa5f89937f5a67258bf63ad6f1a0b1d96dbd4faddfcefc5266ba6611722395c906556be52afe3f565636ad1b17d508b73d8743eeb524be22b3dcbc2c7468d54119c7468449a13d8e3b95811a198f3491de3e7fe942b330407abf82a4ed7c1b311663ac69890f4157015853d91e923037c227a33cdd5ec281ca3f79c44546b9d90ca00f064c99e3dd97911d39fe9c5d0b23a229a234cb36186c4819e8b9c5927726632291d6a418211cc2962e20fe47feb3edf330f2c603a9d48c0fcb5699dbfe5896425c5bac4aee82e57a85aaf4e2513e4f05796b07ba2ee47d80506f8d2c25e50fd14de71e6c418559302f939b0e1abd576f279c4b2e0feb85c1f28ff18f58891ffef132eef2fa09346aee33c28eb130ff28f5b766953334113211996d20011a198e3fc433f9f2541010ae17c1bf202580f6047472fb36857fe843b19f5984009ddc324044e847a4f4a0ab34f719595de37252d6235365e9b84392b061085349d73203a4a13e96f5432ec0fd4a1ee65accdd5e3904df54c1da510b0ff20dcc0c77fcb2c0e0eb605cb0504db87632cf3d8b4dae6e705769d1de354270123cb11450efc60ac47683d7b8d0f811365565fd98c4c8eb936bcab8d069fc33bd801b03adea2e1fbc5aa463d08ca19896d2bf59a071b851e6c239052172f296bfb5e72404790a2181014f3b94a4e97d117b438130368cc39dbb2d198065ae3986547926cd2162f40a29f0c3c8745c0f50fba3852e566d44575c29d39a03f0cda721984b6f440591f355e12d439ff150aab7613499dbd49adabc8676eef023b15b65bfc5ca06948109f23f350db82123535eb8a7433bdabcb909271a6ecbcb58b936a88cd4e8f2e6ff5800175f113253d8fa9ca8885c2f552e657dc603f252e1a8e308f76f0be79e2fb8f5d5fbbe2e30ecadd220723c8c0aea8078cdfcb3868263ff8f0940054da48781893a7e49ad5aff4af300cd804a6b6279ab3ff3afb64491c85194aab760d58a606654f9f4400e8b38591356fbf6425aca26dc85244259ff2b19c41b9f96f3ca9ec1dde434da7d2d392b905ddf3d1f9af93d1af5950bd493f5aa731b4056df31bd267b6b90a079831aaf579be0a39013137aac6d404f518cfd46840647e78bfe706ca4cf5e9c5453e9f7cfd2b8b4c8d169a44e55c88d4a9a7f9474241e221af44860018ab0856972e194cd934"

private def a2UnprotectedPacket : Bytes :=
  a2Header ++ a2Packet.drop a2Header.length

private def a5Header : Bytes := hb "4200bff4"
private def a5Plaintext : Bytes := hb "01"
private def a5Ciphertext : Bytes := hb "655e5cd55c41f69080575d7999c25a5bfb"
private def a5Sample : Bytes := hb "5e5cd55c41f69080575d7999c25a5bfb"
private def a5Mask : Bytes := hb "aefefe7d03"
private def a5Packet : Bytes :=
  hb "4cfe4189655e5cd55c41f69080575d7999c25a5bfb"
private def a5UnprotectedPacket : Bytes := a5Header ++ a5Ciphertext

private def flipFirst : Bytes → Bytes
  | [] => []
  | b :: rest => (b ^^^ 1) :: rest

private def sealThenOpen (prim : CryptoPrimitives) (keys : PacketKeys) (pn : Nat)
    (aad plaintext : Bytes) : Except CryptoError Bytes :=
  match sealPayload prim keys pn aad plaintext with
  | .error e => .error e
  | .ok ciphertext => openPayload prim keys pn aad ciphertext

private def tamperCiphertextOpen (prim : CryptoPrimitives) (keys : PacketKeys) (pn : Nat)
    (aad plaintext : Bytes) : Except CryptoError Bytes :=
  match sealPayload prim keys pn aad plaintext with
  | .error e => .error e
  | .ok ciphertext => openPayload prim keys pn aad (flipFirst ciphertext)

private def tamperAadOpen (prim : CryptoPrimitives) (keys : PacketKeys) (pn : Nat)
    (aad plaintext : Bytes) : Except CryptoError Bytes :=
  match sealPayload prim keys pn aad plaintext with
  | .error e => .error e
  | .ok ciphertext => openPayload prim keys pn (flipFirst aad) ciphertext

private def payloadPlaintext : Bytes := hb "00112233445566778899aabbccddeeff"

private def badAesKey : PacketKeys :=
  { clientInitialKeys with
    key := List.replicate (AeadAlgorithm.keyLength .aes128Gcm - 1) (0 : UInt8) }
private def badChaKey : PacketKeys :=
  { a5Keys with
    key := List.replicate (AeadAlgorithm.keyLength .chacha20Poly1305 - 1) (0 : UInt8) }
private def badAesIv : PacketKeys :=
  { clientInitialKeys with
    iv := List.replicate (AeadAlgorithm.ivLength .aes128Gcm - 1) (0 : UInt8) }
private def badChaIv : PacketKeys :=
  { a5Keys with
    iv := List.replicate (AeadAlgorithm.ivLength .chacha20Poly1305 - 1) (0 : UInt8) }

/-- AES-128-GCM and ChaCha20-Poly1305 payload round-trips with exact associated data, tamper,
key-length, IV-length, and short-ciphertext refusals beside valid controls in the same group. -/
def payloadCases : List CheckCase :=
  [ checkEq "aes128/round-trip" (okCrypto payloadPlaintext)
      (sealThenOpen testPrimitives clientInitialKeys 2 a2Header payloadPlaintext)
  , checkEq "chacha20/round-trip" (okCrypto payloadPlaintext)
      (sealThenOpen testPrimitives a5Keys 654360564 a5Header payloadPlaintext)
  , checkEq "chacha20/a.5-seal-control" (okCrypto a5Ciphertext)
      (sealPayload testPrimitives a5Keys 654360564 a5Header a5Plaintext)
  , checkEq "chacha20/a.5-open-control" (okCrypto a5Plaintext)
      (openPayload testPrimitives a5Keys 654360564 a5Header a5Ciphertext)
  , checkEq "aes128/tampered-ciphertext" (errCrypto .authenticationFailed)
      (tamperCiphertextOpen testPrimitives clientInitialKeys 2 a2Header payloadPlaintext)
  , checkEq "chacha20/tampered-ciphertext" (errCrypto .authenticationFailed)
      (tamperCiphertextOpen testPrimitives a5Keys 654360564 a5Header payloadPlaintext)
  , checkEq "aes128/tampered-aad" (errCrypto .authenticationFailed)
      (tamperAadOpen testPrimitives clientInitialKeys 2 a2Header payloadPlaintext)
  , checkEq "chacha20/tampered-aad" (errCrypto .authenticationFailed)
      (tamperAadOpen testPrimitives a5Keys 654360564 a5Header payloadPlaintext)
  , checkEq "seal/aes-key-length" (errCrypto .invalidKeyLength)
      (sealPayload testPrimitives badAesKey 2 a2Header payloadPlaintext)
  , checkEq "open/aes-key-length" (errCrypto .invalidKeyLength)
      (openPayload testPrimitives badAesKey 2 a2Header a5Ciphertext)
  , checkEq "seal/chacha20-key-length" (errCrypto .invalidKeyLength)
      (sealPayload testPrimitives badChaKey 654360564 a5Header a5Plaintext)
  , checkEq "open/chacha20-key-length" (errCrypto .invalidKeyLength)
      (openPayload testPrimitives badChaKey 654360564 a5Header a5Ciphertext)
  , checkEq "seal/aes-iv-length" (errCrypto .invalidIvLength)
      (sealPayload testPrimitives badAesIv 2 a2Header payloadPlaintext)
  , checkEq "open/aes-iv-length" (errCrypto .invalidIvLength)
      (openPayload testPrimitives badAesIv 2 a2Header a5Ciphertext)
  , checkEq "seal/chacha20-iv-length" (errCrypto .invalidIvLength)
      (sealPayload testPrimitives badChaIv 654360564 a5Header a5Plaintext)
  , checkEq "open/chacha20-iv-length" (errCrypto .invalidIvLength)
      (openPayload testPrimitives badChaIv 654360564 a5Header a5Ciphertext)
  , checkEq "open/short-ciphertext" (errCrypto .authenticationFailed)
      (openPayload testPrimitives a5Keys 654360564 a5Header
        (a5Ciphertext.take (AeadAlgorithm.tagLength .chacha20Poly1305 - 1)))
  ]

private def roundTripFirstByte (longHeader : Bool) (pnLen : Nat) : UInt8 :=
  if longHeader then
    match pnLen with
    | 1 => 0xC0
    | 2 => 0xC1
    | 3 => 0xC2
    | _ => 0xC3
  else
    match pnLen with
    | 1 => 0x40
    | 2 => 0x41
    | 3 => 0x42
    | _ => 0x43

private def roundTripPnField (pnLen : Nat) : Bytes :=
  match pnLen with
  | 1 => [0x11]
  | 2 => [0x11, 0x22]
  | 3 => [0x11, 0x22, 0x33]
  | _ => [0x11, 0x22, 0x33, 0x44]

private def roundTripPayload : Bytes :=
  [0x50, 0x51, 0x52, 0x53, 0x54, 0x55, 0x56, 0x57, 0x58, 0x59,
   0x5a, 0x5b, 0x5c, 0x5d, 0x5e, 0x5f, 0x60, 0x61, 0x62, 0x63]

private def roundTripPacket (longHeader : Bool) (pnLen : Nat) : Bytes × Nat :=
  if longHeader then
    let headerPrefix : Bytes :=
      [roundTripFirstByte true pnLen, 0x00, 0x00, 0x00, 0x01]
    (headerPrefix ++ roundTripPnField pnLen ++ roundTripPayload, headerPrefix.length)
  else
    let headerPrefix : Bytes := [roundTripFirstByte false pnLen]
    (headerPrefix ++ roundTripPnField pnLen ++ roundTripPayload, headerPrefix.length)

private def protectThenRemove (keys : PacketKeys) (pnOffset : Nat) (packet : Bytes) :
    Except ProtectionError Bytes :=
  match applyHeaderProtection testPrimitives keys pnOffset packet with
  | .error e => .error e
  | .ok masked => removeHeaderProtection testPrimitives keys pnOffset masked

private def headerRoundTripCases (longHeader : Bool) (pnLen : Nat) : List CheckCase :=
  let tag := (if longHeader then "long" else "short") ++ s!"/pn{pnLen}"
  let keys := if longHeader then clientInitialKeys else a5Keys
  let packet := roundTripPacket longHeader pnLen
  [ checkEq s!"{tag}/protect-remove" (okBytes packet.1)
      (protectThenRemove keys packet.2 packet.1)
  ]

private def rfcHeaderCases : List CheckCase :=
  [ checkEq "a.2/sample" (okBytes a2Sample) (headerProtectionSample 18 a2Packet)
  , checkEq "a.2/compute-header-mask" (okBytes a2Mask)
      (computeHeaderMask testPrimitives clientInitialKeys 18 a2Packet)
  , checkEq "a.2/apply-header-mask" (okBytes a2ProtectedHeader)
      (applyHeaderMask 18 a2Mask a2Header)
  , checkEq "a.2/apply-header-protection" (okBytes a2Packet)
      (applyHeaderProtection testPrimitives clientInitialKeys 18 a2UnprotectedPacket)
  , checkEq "a.2/remove-header-protection" (okBytes a2UnprotectedPacket)
      (removeHeaderProtection testPrimitives clientInitialKeys 18 a2Packet)
  , checkEq "a.5/sample" (okBytes a5Sample) (headerProtectionSample 1 a5Packet)
  , checkEq "a.5/compute-header-mask" (okBytes a5Mask)
      (computeHeaderMask testPrimitives a5Keys 1 a5Packet)
  , checkEq "a.5/apply-header-mask" (okBytes a5Packet)
      (applyHeaderMask 1 a5Mask a5UnprotectedPacket)
  , checkEq "a.5/remove-header-mask" (okBytes a5UnprotectedPacket)
      (removeHeaderMask 1 a5Mask a5Packet)
  , checkEq "a.5/apply-header-protection" (okBytes a5Packet)
      (applyHeaderProtection testPrimitives a5Keys 1 a5UnprotectedPacket)
  , checkEq "a.5/remove-header-protection" (okBytes a5UnprotectedPacket)
      (removeHeaderProtection testPrimitives a5Keys 1 a5Packet)
  ]

private def headerMalformedCases : List CheckCase :=
  [ checkEq "sample/short-packet" (errBytes .insufficientSample)
      (headerProtectionSample 1 (a5Packet.take 20))
  , checkEq "apply-protection/short-packet" (errBytes .insufficientSample)
      (applyHeaderProtection testPrimitives a5Keys 1 (a5UnprotectedPacket.take 20))
  , checkEq "remove-protection/short-packet" (errBytes .insufficientSample)
      (removeHeaderProtection testPrimitives a5Keys 1 (a5Packet.take 20))
  , checkEq "apply-protection/zero-offset" (errBytes .invalidPacketNumberOffset)
      (applyHeaderProtection testPrimitives a5Keys 0 a5UnprotectedPacket)
  , checkEq "remove-protection/zero-offset" (errBytes .invalidPacketNumberOffset)
      (removeHeaderProtection testPrimitives a5Keys 0 a5Packet)
  , checkEq "apply-mask/zero-offset" (errBytes .invalidPacketNumberOffset)
      (applyHeaderMask 0 a5Mask a5UnprotectedPacket)
  , checkEq "apply-mask/control" (okBytes a5Packet)
      (applyHeaderMask 1 a5Mask a5UnprotectedPacket)
  , checkEq "remove-mask/control" (okBytes a5UnprotectedPacket)
      (removeHeaderMask 1 a5Mask a5Packet)
  , checkEq "apply-mask/length-4" (errBytes .invalidMaskLength)
      (applyHeaderMask 1 [1, 2, 3, 4] a5UnprotectedPacket)
  , checkEq "remove-mask/length-4" (errBytes .invalidMaskLength)
      (removeHeaderMask 1 [1, 2, 3, 4] a5Packet)
  ]

/-- Header-protection round-trips for long and short headers across packet-number lengths 1–4,
the RFC 9001 Appendix A.2 and A.5 sample, mask, and protected-packet vectors, and short-packet,
zero-offset, and 4-byte-mask refusals beside valid controls in the same group. -/
def headerCases : List CheckCase :=
  rfcHeaderCases
    ++ headerRoundTripCases true 1 ++ headerRoundTripCases true 2
    ++ headerRoundTripCases true 3 ++ headerRoundTripCases true 4
    ++ headerRoundTripCases false 1 ++ headerRoundTripCases false 2
    ++ headerRoundTripCases false 3 ++ headerRoundTripCases false 4
    ++ headerMalformedCases

private def expectedLimitMinus1Seal (s : PacketSendState) (pn : Nat)
    (aad plaintext : Bytes) :
    Except ProtectionError (Bytes × PacketSendState) :=
  match testPrimitives.aeadSeal s.keys.algorithm s.keys.key
      (nonceBytes s.keys.iv pn) aad plaintext with
  | .error e => .error (.crypto e)
  | .ok ciphertext => .ok (ciphertext, { s with encrypted := s.encrypted + 1 })

private def keyUpdateFields (s : PacketSendState) :
    Option (Bool × Nat × Bytes × AeadAlgorithm) :=
  match startKeyUpdate testPrimitives s with
  | .error _ => none
  | .ok s' => some (s'.phase, s'.encrypted, s'.keys.hpKey, s'.keys.algorithm)

/-- Send-state confidentiality-limit enforcement and counter increment, key-update phase toggle,
counter reset, and header-protection key and algorithm preservation, and integrity-limit
enforcement beside valid controls in the same group. -/
def phaseLimitCases : List CheckCase :=
  let aesConfLimit := AeadAlgorithm.confidentialityLimit .aes128Gcm
  let chaConfLimit := AeadAlgorithm.confidentialityLimit .chacha20Poly1305
  let aesIntLimit := AeadAlgorithm.integrityLimit .aes128Gcm
  let chaIntLimit := AeadAlgorithm.integrityLimit .chacha20Poly1305
  let aesMinus1 : PacketSendState :=
    { keys := clientInitialKeys, phase := false, encrypted := aesConfLimit - 1 }
  let aesAtLimit : PacketSendState :=
    { keys := clientInitialKeys, phase := false, encrypted := aesConfLimit }
  let chaMinus1 : PacketSendState :=
    { keys := a5Keys, phase := true, encrypted := chaConfLimit - 1 }
  let chaAtLimit : PacketSendState :=
    { keys := a5Keys, phase := true, encrypted := chaConfLimit }
  let sFalse : PacketSendState := { keys := a5Keys, phase := false, encrypted := 5 }
  let sTrue : PacketSendState := { keys := a5Keys, phase := true, encrypted := 9 }
  [ checkEq "init/control" { keys := a5Keys, phase := false, encrypted := 0 }
      (PacketSendState.init a5Keys)
  , checkEq "seal/aes-limit-minus-1" (expectedLimitMinus1Seal aesMinus1 5 [] [0x01])
      (sealWithSendState testPrimitives aesMinus1 5 [] [0x01])
  , checkEq "seal/aes-at-limit" (errSend .confidentialityLimitExceeded)
      (sealWithSendState testPrimitives aesAtLimit 5 [] [0x01])
  , checkEq "seal/chacha20-limit-minus-1"
      (okSend (a5Ciphertext, { chaMinus1 with encrypted := chaConfLimit }))
      (sealWithSendState testPrimitives chaMinus1 654360564 a5Header a5Plaintext)
  , checkEq "seal/chacha20-at-limit" (errSend .confidentialityLimitExceeded)
      (sealWithSendState testPrimitives chaAtLimit 654360564 a5Header a5Plaintext)
  , checkEq "start-key-update/false-to-true"
      (some (true, 0, a5Keys.hpKey, a5Keys.algorithm))
      (keyUpdateFields sFalse)
  , checkEq "start-key-update/true-to-false"
      (some (false, 0, a5Keys.hpKey, a5Keys.algorithm))
      (keyUpdateFields sTrue)
  , checkEq "integrity/aes128-at-limit" (errIntegrity .integrityLimitExceeded)
      (recordIntegrityFailure { algorithm := .aes128Gcm, failed := aesIntLimit })
  , checkEq "integrity/aes128-limit-minus-1"
      (okIntegrity { algorithm := .aes128Gcm, failed := aesIntLimit })
      (recordIntegrityFailure { algorithm := .aes128Gcm, failed := aesIntLimit - 1 })
  , checkEq "integrity/chacha20-at-limit" (errIntegrity .integrityLimitExceeded)
      (recordIntegrityFailure { algorithm := .chacha20Poly1305, failed := chaIntLimit })
  , checkEq "integrity/chacha20-limit-minus-1"
      (okIntegrity { algorithm := .chacha20Poly1305, failed := chaIntLimit })
      (recordIntegrityFailure { algorithm := .chacha20Poly1305, failed := chaIntLimit - 1 })
  , checkEq "integrity/control-zero"
      (okIntegrity { algorithm := .aes128Gcm, failed := 1 })
      (recordIntegrityFailure { algorithm := .aes128Gcm, failed := 0 })
  ]

def groups : List CheckGroup :=
  [ { name := "contract/protection/payload", cases := payloadCases }
  , { name := "contract/protection/header", cases := headerCases }
  , { name := "contract/protection/phases-limits", cases := phaseLimitCases }
  ]

end Protection
end Contracts
end QuicCheck
