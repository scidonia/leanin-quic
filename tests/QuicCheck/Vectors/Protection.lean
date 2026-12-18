import QuicCheck.Vectors.Crypto
import QuicCheck.Check

/-!
# Packet protection check vectors

Public `Quic.Protection` checks over the deterministic pure-Lean
`QuicCheck.TestCrypto.testPrimitives`: RFC 9001 Appendix A.2 client Initial and A.3 server
Initial protected packets, the Appendix A.5 ChaCha20-Poly1305 short-header packet, header and
payload round-trips, and malformed or limit cases paired with valid controls in the same group.
-/

namespace QuicCheck
namespace Vectors
namespace Protection

open Quic
open QuicCheck
open QuicCheck.TestCrypto

private def hb (s : String) : Bytes := hexBytes s

private def okBytes (b : Bytes) : Except ProtectionError Bytes := .ok b
private def errBytes (e : ProtectionError) : Except ProtectionError Bytes := .error e
private def okCrypto (b : Bytes) : Except CryptoError Bytes := .ok b
private def errCrypto (e : CryptoError) : Except CryptoError Bytes := .error e
private def okSend (p : Bytes × PacketSendState) : Except ProtectionError (Bytes × PacketSendState) :=
  .ok p
private def errSend (e : ProtectionError) : Except ProtectionError (Bytes × PacketSendState) :=
  .error e
private def okStart (s : PacketSendState) : Except ProtectionError PacketSendState := .ok s
private def errStart (e : ProtectionError) : Except ProtectionError PacketSendState := .error e
private def okIntegrity (s : IntegrityState) : Except ProtectionError IntegrityState := .ok s
private def errIntegrity (e : ProtectionError) : Except ProtectionError IntegrityState :=
  .error e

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

private def a5Secret : Bytes :=
  hb "9ac312a7f877468ebe69422748ad00a15443f18203a07d6060f688f30f21632b"
private def a5Key : Bytes :=
  hb "c6d98ff3441c3fe1b2182094f69caa2ed4b716b65488960a7a984979fb23e1c8"
private def a5Iv : Bytes := hb "e0459b3474bdd0e44a41c144"
private def a5Hp : Bytes :=
  hb "25a282b9e82f06f21f488917a4fc8f1b73573685608597d0efcb076b0ab7a7a4"
private def a5Ku : Bytes :=
  hb "1223504755036d556342ee9361d253421a826c9ecdf3c7148684b36b714881f9"
private def a5Keys : PacketKeys :=
  ⟨.chacha20Poly1305, a5Secret, a5Key, a5Iv, a5Hp⟩
private def a5UpdatedKeys : PacketKeys :=
  ⟨.chacha20Poly1305, a5Ku,
    hkdfExpandLabelBytes a5Ku "quic key" 32,
    hkdfExpandLabelBytes a5Ku "quic iv" 12,
    a5Hp⟩

private def a5Header : Bytes := hb "4200bff4"
private def a5Plaintext : Bytes := hb "01"
private def a5Ciphertext : Bytes := hb "655e5cd55c41f69080575d7999c25a5bfb"
private def a5Sample : Bytes := hb "5e5cd55c41f69080575d7999c25a5bfb"
private def a5Mask : Bytes := hb "aefefe7d03"
private def a5ProtectedHeader : Bytes := hb "4cfe4189"
private def a5Packet : Bytes := hb "4cfe4189655e5cd55c41f69080575d7999c25a5bfb"
private def a5UnprotectedPacket : Bytes := a5Header ++ a5Ciphertext

private def a2Header : Bytes :=
  hb "c300000001088394c8f03e5157080000449e00000002"
private def a2Sample : Bytes := hb "d1b1c98dd7689fb8ec11d242b123dc9b"
private def a2Mask : Bytes := hb "437b9aec36"
private def a2ProtectedHeader : Bytes :=
  hb "c000000001088394c8f03e5157080000449e7b9aec34"
private def a2FrameHex : Bytes := hb "
060040f1010000ed0303ebf8fa56f12939b9584a3896472ec40bb863cfd3e868
04fe3a47f06a2b69484c00000413011302010000c000000010000e00000b6578
616d706c652e636f6dff01000100000a00080006001d00170018001000070005
04616c706e000500050100000000003300260024001d00209370b2c9caa47fba
baf4559fedba753de171fa71f50f1ce15d43e994ec74d748002b000302030400
0d0010000e0403050306030203080408050806002d00020101001c0002400100
3900320408ffffffffffffffff05048000ffff07048000ffff08011001048000
75300901100f088394c8f03e51570806048000ffff
"
private def a2Packet : Bytes := hb "
c000000001088394c8f03e5157080000449e7b9aec34d1b1c98dd7689fb8ec11
d242b123dc9bd8bab936b47d92ec356c0bab7df5976d27cd449f63300099f399
1c260ec4c60d17b31f8429157bb35a1282a643a8d2262cad67500cadb8e7378c
8eb7539ec4d4905fed1bee1fc8aafba17c750e2c7ace01e6005f80fcb7df6212
30c83711b39343fa028cea7f7fb5ff89eac2308249a02252155e2347b63d58c5
457afd84d05dfffdb20392844ae812154682e9cf012f9021a6f0be17ddd0c208
4dce25ff9b06cde535d0f920a2db1bf362c23e596d11a4f5a6cf3948838a3aec
4e15daf8500a6ef69ec4e3feb6b1d98e610ac8b7ec3faf6ad760b7bad1db4ba3
485e8a94dc250ae3fdb41ed15fb6a8e5eba0fc3dd60bc8e30c5c4287e53805db
059ae0648db2f64264ed5e39be2e20d82df566da8dd5998ccabdae053060ae6c
7b4378e846d29f37ed7b4ea9ec5d82e7961b7f25a9323851f681d582363aa5f8
9937f5a67258bf63ad6f1a0b1d96dbd4faddfcefc5266ba6611722395c906556
be52afe3f565636ad1b17d508b73d8743eeb524be22b3dcbc2c7468d54119c74
68449a13d8e3b95811a198f3491de3e7fe942b330407abf82a4ed7c1b311663a
c69890f4157015853d91e923037c227a33cdd5ec281ca3f79c44546b9d90ca00
f064c99e3dd97911d39fe9c5d0b23a229a234cb36186c4819e8b9c5927726632
291d6a418211cc2962e20fe47feb3edf330f2c603a9d48c0fcb5699dbfe58964
25c5bac4aee82e57a85aaf4e2513e4f05796b07ba2ee47d80506f8d2c25e50fd
14de71e6c418559302f939b0e1abd576f279c4b2e0feb85c1f28ff18f58891ff
ef132eef2fa09346aee33c28eb130ff28f5b766953334113211996d20011a198
e3fc433f9f2541010ae17c1bf202580f6047472fb36857fe843b19f5984009dd
c324044e847a4f4a0ab34f719595de37252d6235365e9b84392b061085349d73
203a4a13e96f5432ec0fd4a1ee65accdd5e3904df54c1da510b0ff20dcc0c77f
cb2c0e0eb605cb0504db87632cf3d8b4dae6e705769d1de354270123cb11450e
fc60ac47683d7b8d0f811365565fd98c4c8eb936bcab8d069fc33bd801b03ade
a2e1fbc5aa463d08ca19896d2bf59a071b851e6c239052172f296bfb5e724047
90a2181014f3b94a4e97d117b438130368cc39dbb2d198065ae3986547926cd2
162f40a29f0c3c8745c0f50fba3852e566d44575c29d39a03f0cda721984b6f4
40591f355e12d439ff150aab7613499dbd49adabc8676eef023b15b65bfc5ca0
6948109f23f350db82123535eb8a7433bdabcb909271a6ecbcb58b936a88cd4e
8f2e6ff5800175f113253d8fa9ca8885c2f552e657dc603f252e1a8e308f76f0
be79e2fb8f5d5fbbe2e30ecadd220723c8c0aea8078cdfcb3868263ff8f09400
54da48781893a7e49ad5aff4af300cd804a6b6279ab3ff3afb64491c85194aab
760d58a606654f9f4400e8b38591356fbf6425aca26dc85244259ff2b19c41b9
f96f3ca9ec1dde434da7d2d392b905ddf3d1f9af93d1af5950bd493f5aa731b4
056df31bd267b6b90a079831aaf579be0a39013137aac6d404f518cfd4684064
7e78bfe706ca4cf5e9c5453e9f7cfd2b8b4c8d169a44e55c88d4a9a7f9474241
e221af44860018ab0856972e194cd934
"
private def a2Payload : Bytes :=
  a2FrameHex ++ List.replicate (1162 - a2FrameHex.length) (0 : UInt8)
private def a2Ciphertext : Bytes := a2Packet.drop a2Header.length

private def a3Header : Bytes :=
  hb "c1000000010008f067a5502a4262b50040750001"
private def a3Sample : Bytes := hb "2cd0991cd25b0aac406a5816b6394100"
private def a3Mask : Bytes := hb "2ec0d8356a"
private def a3ProtectedHeader : Bytes :=
  hb "cf000000010008f067a5502a4262b5004075c0d9"
private def a3Payload : Bytes := hb "
02000000000600405a020000560303eefce7f7b37ba1d1632e96677825ddf739
88cfc79825df566dc5430b9a045a1200130100002e00330024001d00209d3c94
0d89690b84d08a60993c144eca684d1081287c834d5311bcf32bb9da1a002b00
020304
"
private def a3Packet : Bytes := hb "
cf000000010008f067a5502a4262b5004075c0d95a482cd0991cd25b0aac406a
5816b6394100f37a1c69797554780bb38cc5a99f5ede4cf73c3ec2493a1839b3
dbcba3f6ea46c5b7684df3548e7ddeb9c3bf9c73cc3f3bded74b562bfb19fb84
022f8ef4cdd93795d77d06edbb7aaf2f58891850abbdca3d20398c276456cbc4
2158407dd074ee
"
private def a3Ciphertext : Bytes := a3Packet.drop a3Header.length
private def a3UnprotectedPacket : Bytes := a3Header ++ a3Ciphertext

private def flipFirst (bs : Bytes) : Bytes :=
  match bs with
  | [] => []
  | b :: rest => (b ^^^ 1) :: rest

private def flipLast : Bytes → Bytes
  | [] => []
  | b :: rest =>
      match rest with
      | [] => [b ^^^ 1]
      | _ => b :: flipLast rest

private def a2UnprotectedPacket : Bytes := a2Header ++ a2Ciphertext

/-- RFC 9001 Appendix A.2 client Initial packet, ciphertext, sample, mask, and protected header. -/
def a2Cases : List CheckCase :=
  [ checkEq "lengths/header-22" 22 a2Header.length
  , checkEq "lengths/payload-1162" 1162 a2Payload.length
  , checkEq "lengths/ciphertext-1178" 1178 a2Ciphertext.length
  , checkEq "lengths/packet-1200" 1200 a2Packet.length
  , checkEq "sample" (okBytes a2Sample) (headerProtectionSample 18 a2Packet)
  , checkEq "mask" (okBytes a2Mask)
      (computeHeaderMask testPrimitives clientInitialKeys 18 a2Packet)
  , checkEq "apply-header-mask" (okBytes a2ProtectedHeader)
      (applyHeaderMask 18 a2Mask a2Header)
  , checkEq "seal" (okCrypto a2Ciphertext)
      (sealPayload testPrimitives clientInitialKeys 2 a2Header a2Payload)
  , checkEq "open" (okCrypto a2Payload)
      (openPayload testPrimitives clientInitialKeys 2 a2Header a2Ciphertext)
  , checkEq "apply-header-protection" (okBytes a2Packet)
      (applyHeaderProtection testPrimitives clientInitialKeys 18 a2UnprotectedPacket)
  , checkEq "remove-header-protection" (okBytes a2UnprotectedPacket)
      (removeHeaderProtection testPrimitives clientInitialKeys 18 a2Packet)
  , checkEq "remove-header-mask" (okBytes a2UnprotectedPacket)
      (removeHeaderMask 18 a2Mask a2Packet)
  ]

/-- RFC 9001 Appendix A.3 server Initial packet, ciphertext, sample, mask, and protected header. -/
def a3Cases : List CheckCase :=
  [ checkEq "lengths/header-20" 20 a3Header.length
  , checkEq "lengths/payload-99" 99 a3Payload.length
  , checkEq "lengths/ciphertext-115" 115 a3Ciphertext.length
  , checkEq "lengths/packet-135" 135 a3Packet.length
  , checkEq "protected-header-prefix" a3ProtectedHeader (a3Packet.take a3Header.length)
  , checkEq "sample" (okBytes a3Sample) (headerProtectionSample 18 a3Packet)
  , checkEq "mask" (okBytes a3Mask)
      (computeHeaderMask testPrimitives serverInitialKeys 18 a3Packet)
  , checkEq "seal" (okCrypto a3Ciphertext)
      (sealPayload testPrimitives serverInitialKeys 1 a3Header a3Payload)
  , checkEq "open" (okCrypto a3Payload)
      (openPayload testPrimitives serverInitialKeys 1 a3Header a3Ciphertext)
  , checkEq "apply-header-protection" (okBytes a3Packet)
      (applyHeaderProtection testPrimitives serverInitialKeys 18 a3UnprotectedPacket)
  , checkEq "remove-header-protection" (okBytes a3UnprotectedPacket)
      (removeHeaderProtection testPrimitives serverInitialKeys 18 a3Packet)
  , checkEq "remove-header-mask" (okBytes a3UnprotectedPacket)
      (removeHeaderMask 18 a3Mask a3Packet)
  ]

/-- RFC 9001 Appendix A.5 ChaCha20-Poly1305 short-header packet. -/
def a5Cases : List CheckCase :=
  [ checkEq "lengths/ciphertext-17" 17 a5Ciphertext.length
  , checkEq "lengths/packet-21" 21 a5Packet.length
  , checkEq "protected-header-prefix" a5ProtectedHeader (a5Packet.take a5Header.length)
  , checkEq "seal" (okCrypto a5Ciphertext)
      (sealPayload testPrimitives a5Keys 654360564 a5Header a5Plaintext)
  , checkEq "open" (okCrypto a5Plaintext)
      (openPayload testPrimitives a5Keys 654360564 a5Header a5Ciphertext)
  , checkEq "sample" (okBytes a5Sample) (headerProtectionSample 1 a5Packet)
  , checkEq "mask" (okBytes a5Mask) (computeHeaderMask testPrimitives a5Keys 1 a5Packet)
  , checkEq "apply-header-mask" (okBytes a5Packet)
      (applyHeaderMask 1 a5Mask a5UnprotectedPacket)
  , checkEq "remove-header-mask" (okBytes a5UnprotectedPacket)
      (removeHeaderMask 1 a5Mask a5Packet)
  , checkEq "apply-header-protection" (okBytes a5Packet)
      (applyHeaderProtection testPrimitives a5Keys 1 a5UnprotectedPacket)
  , checkEq "remove-header-protection" (okBytes a5UnprotectedPacket)
      (removeHeaderProtection testPrimitives a5Keys 1 a5Packet)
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
      [roundTripFirstByte true pnLen, 0x00, 0x00, 0x00, 0x01];
    (headerPrefix ++ roundTripPnField pnLen ++ roundTripPayload, headerPrefix.length)
  else
    let headerPrefix : Bytes := [roundTripFirstByte false pnLen];
    (headerPrefix ++ roundTripPnField pnLen ++ roundTripPayload, headerPrefix.length)

private def roundTripCases (longHeader : Bool) (pnLen : Nat) : List CheckCase :=
  let tag := (if longHeader then "long" else "short") ++ s!"/pn{pnLen}"
  let keys := if longHeader then clientInitialKeys else a5Keys
  let pkt := roundTripPacket longHeader pnLen
  let packet := pkt.1
  let pnOffset := pkt.2
  let protectedPacket := applyHeaderProtection testPrimitives keys pnOffset packet
  [ checkEq s!"{tag}/protect-remove" (okBytes packet)
      (protectedPacket >>= removeHeaderProtection testPrimitives keys pnOffset)
  , checkEq s!"{tag}/sample-preserved" (headerProtectionSample pnOffset packet)
      (match protectedPacket with
       | .error e => .error e
       | .ok p => headerProtectionSample pnOffset p)
  , checkEq s!"{tag}/mask-round-trip" (okBytes packet)
      ((applyHeaderMask pnOffset a5Mask packet) >>= removeHeaderMask pnOffset a5Mask)
  , checkEq s!"{tag}/mask-inverse-round-trip" (okBytes packet)
      ((removeHeaderMask pnOffset a5Mask packet) >>= applyHeaderMask pnOffset a5Mask)
  ]

def headerRoundTripCases : List CheckCase :=
  roundTripCases true 1 ++ roundTripCases true 2 ++ roundTripCases true 3
    ++ roundTripCases true 4 ++ roundTripCases false 1 ++ roundTripCases false 2
    ++ roundTripCases false 3 ++ roundTripCases false 4

private def sealOpen (prim : CryptoPrimitives) (keys : PacketKeys) (pn : Nat)
    (aad plaintext : Bytes) : Except CryptoError Bytes :=
  match sealPayload prim keys pn aad plaintext with
  | .error e => .error e
  | .ok ct => openPayload prim keys pn aad ct

def payloadRoundTripCases : List CheckCase :=
  let aad := hb "deadbeef"
  let plaintext := hb "00112233445566778899aabbccddeeff"
  [ checkEq "aes128/nonempty" (okCrypto plaintext)
      (sealOpen testPrimitives clientInitialKeys 37 aad plaintext)
  , checkEq "aes128/empty" (okCrypto [])
      (sealOpen testPrimitives clientInitialKeys 0 [] [])
  , checkEq "chacha20/nonempty" (okCrypto plaintext)
      (sealOpen testPrimitives a5Keys 0x0102 [] plaintext)
  , checkEq "chacha20/a.5-round-trip" (okCrypto (hb "01"))
      (sealOpen testPrimitives a5Keys 654360564 a5Header (hb "01"))
  ]

private def shortMaskPrimitives : CryptoPrimitives :=
  { testPrimitives with headerMask := fun _ _ _ => .ok [1, 2, 3, 4] }

private def failingMaskPrimitives : CryptoPrimitives :=
  { testPrimitives with headerMask := fun _ _ _ => .error .invalidOutputLength }

private def badA5HpKeys : PacketKeys :=
  { a5Keys with hpKey := List.replicate 31 (0 : UInt8) }

def headerMalformedCases : List CheckCase :=
  [ checkEq "sample/control" (okBytes a5Sample) (headerProtectionSample 1 a5Packet)
  , checkEq "sample/short-packet" (errBytes .insufficientSample)
      (headerProtectionSample 1 (a5Packet.take 20))
  , checkEq "sample/offset-too-large" (errBytes .insufficientSample)
      (headerProtectionSample 6 a5Packet)
  , checkEq "mask/control" (okBytes a5Mask)
      (computeHeaderMask testPrimitives a5Keys 1 a5Packet)
  , checkEq "mask/zero-offset" (errBytes .invalidPacketNumberOffset)
      (computeHeaderMask testPrimitives a5Keys 0 a5Packet)
  , checkEq "mask/short-packet" (errBytes .insufficientSample)
      (computeHeaderMask testPrimitives a5Keys 1 (a5Packet.take 20))
  , checkEq "mask/bad-hp-key-length" (errBytes (.crypto .invalidHpKeyLength))
      (computeHeaderMask testPrimitives badA5HpKeys 1 a5Packet)
  , checkEq "mask/primitive-short-mask" (errBytes .invalidMaskLength)
      (computeHeaderMask shortMaskPrimitives a5Keys 1 a5Packet)
  , checkEq "mask/primitive-error" (errBytes (.crypto .invalidOutputLength))
      (computeHeaderMask failingMaskPrimitives a5Keys 1 a5Packet)
  , checkEq "apply-mask/control" (okBytes a5Packet)
      (applyHeaderMask 1 a5Mask a5UnprotectedPacket)
  , checkEq "apply-mask/length-4" (errBytes .invalidMaskLength)
      (applyHeaderMask 1 [1, 2, 3, 4] a5UnprotectedPacket)
  , checkEq "apply-mask/zero-offset" (errBytes .invalidPacketNumberOffset)
      (applyHeaderMask 0 a5Mask a5UnprotectedPacket)
  , checkEq "apply-mask/truncated" (errBytes .truncated)
      (applyHeaderMask 1 a5Mask (a5Packet.take 4))
  , checkEq "remove-mask/control" (okBytes a5UnprotectedPacket)
      (removeHeaderMask 1 a5Mask a5Packet)
  , checkEq "remove-mask/length-4" (errBytes .invalidMaskLength)
      (removeHeaderMask 1 [1, 2, 3, 4] a5Packet)
  , checkEq "remove-mask/zero-offset" (errBytes .invalidPacketNumberOffset)
      (removeHeaderMask 0 a5Mask a5Packet)
  , checkEq "remove-mask/truncated" (errBytes .truncated)
      (removeHeaderMask 1 a5Mask (a5Packet.take 4))
  , checkEq "apply-protection/control" (okBytes a5Packet)
      (applyHeaderProtection testPrimitives a5Keys 1 a5UnprotectedPacket)
  , checkEq "apply-protection/zero-offset" (errBytes .invalidPacketNumberOffset)
      (applyHeaderProtection testPrimitives a5Keys 0 a5UnprotectedPacket)
  , checkEq "apply-protection/short-sample" (errBytes .insufficientSample)
      (applyHeaderProtection testPrimitives a5Keys 1 (a5UnprotectedPacket.take 20))
  , checkEq "apply-protection/bad-hp-key" (errBytes (.crypto .invalidHpKeyLength))
      (applyHeaderProtection testPrimitives badA5HpKeys 1 a5UnprotectedPacket)
  , checkEq "remove-protection/control" (okBytes a5UnprotectedPacket)
      (removeHeaderProtection testPrimitives a5Keys 1 a5Packet)
  , checkEq "remove-protection/zero-offset" (errBytes .invalidPacketNumberOffset)
      (removeHeaderProtection testPrimitives a5Keys 0 a5Packet)
  , checkEq "remove-protection/short-sample" (errBytes .insufficientSample)
      (removeHeaderProtection testPrimitives a5Keys 1 (a5Packet.take 20))
  ]

private def shortAesKey : PacketKeys :=
  { clientInitialKeys with key := List.replicate 15 (0 : UInt8) }
private def shortAesIv : PacketKeys :=
  { clientInitialKeys with iv := List.replicate 11 (0 : UInt8) }
private def shortA5Key : PacketKeys :=
  { a5Keys with key := List.replicate 31 (0 : UInt8) }
private def shortA5Iv : PacketKeys :=
  { a5Keys with iv := List.replicate 11 (0 : UInt8) }
private def failingSealPrimitives : CryptoPrimitives :=
  { testPrimitives with aeadSeal := fun _ _ _ _ _ => .error .invalidOutputLength }
private def failingOpenPrimitives : CryptoPrimitives :=
  { testPrimitives with aeadOpen := fun _ _ _ _ _ => .error .invalidOutputLength }

def payloadMalformedCases : List CheckCase :=
  [ checkEq "seal/control-chacha" (okCrypto a5Ciphertext)
      (sealPayload testPrimitives a5Keys 654360564 a5Header a5Plaintext)
  , checkEq "open/control-chacha" (okCrypto a5Plaintext)
      (openPayload testPrimitives a5Keys 654360564 a5Header a5Ciphertext)
  , checkEq "seal/control-aes" (okCrypto a2Ciphertext)
      (sealPayload testPrimitives clientInitialKeys 2 a2Header a2Payload)
  , checkEq "open/tampered-ciphertext" (errCrypto .authenticationFailed)
      (openPayload testPrimitives a5Keys 654360564 a5Header (flipFirst a5Ciphertext))
  , checkEq "open/tampered-aad" (errCrypto .authenticationFailed)
      (openPayload testPrimitives a5Keys 654360564 (flipFirst a5Header) a5Ciphertext)
  , checkEq "open/tampered-tag" (errCrypto .authenticationFailed)
      (openPayload testPrimitives a5Keys 654360564 a5Header (flipLast a5Ciphertext))
  , checkEq "open/short-ciphertext" (errCrypto .authenticationFailed)
      (openPayload testPrimitives a5Keys 654360564 a5Header (a5Ciphertext.take 15))
  , checkEq "seal/aes-key-length-15" (errCrypto .invalidKeyLength)
      (sealPayload testPrimitives shortAesKey 2 a2Header a2Payload)
  , checkEq "seal/chacha-key-length-31" (errCrypto .invalidKeyLength)
      (sealPayload testPrimitives shortA5Key 654360564 a5Header a5Plaintext)
  , checkEq "open/aes-key-length-15" (errCrypto .invalidKeyLength)
      (openPayload testPrimitives shortAesKey 2 a2Header a2Ciphertext)
  , checkEq "seal/aes-iv-length-11" (errCrypto .invalidIvLength)
      (sealPayload testPrimitives shortAesIv 2 a2Header a2Payload)
  , checkEq "seal/chacha-iv-length-11" (errCrypto .invalidIvLength)
      (sealPayload testPrimitives shortA5Iv 654360564 a5Header a5Plaintext)
  , checkEq "open/chacha-iv-length-11" (errCrypto .invalidIvLength)
      (openPayload testPrimitives shortA5Iv 654360564 a5Header a5Ciphertext)
  , checkEq "seal/packet-number-at-2^62" (errCrypto .invalidPacketNumber)
      (sealPayload testPrimitives a5Keys (2 ^ 62) a5Header a5Plaintext)
  , checkEq "open/packet-number-at-2^62" (errCrypto .invalidPacketNumber)
      (openPayload testPrimitives a5Keys (2 ^ 62) a5Header a5Ciphertext)
  , checkEq "seal/primitive-error-propagates" (errCrypto .invalidOutputLength)
      (sealPayload failingSealPrimitives a5Keys 654360564 a5Header a5Plaintext)
  , checkEq "open/primitive-error-propagates" (errCrypto .invalidOutputLength)
      (openPayload failingOpenPrimitives a5Keys 654360564 a5Header a5Ciphertext)
  ]

private def expectedAesSeal (s : PacketSendState) (pn : Nat) (aad pt : Bytes) :
    Except ProtectionError (Bytes × PacketSendState) :=
  match testPrimitives.aeadSeal .aes128Gcm s.keys.key
      (nonceBytes s.keys.iv pn) aad pt with
  | .ok ct => .ok (ct, { s with encrypted := s.encrypted + 1 })
  | .error e => .error (.crypto e)

private def failingKuPrimitives : CryptoPrimitives :=
  { testPrimitives with
    hkdfExpandLabel := fun secret label len =>
      if label = "quic ku" then .error .invalidOutputLength
      else testPrimitives.hkdfExpandLabel secret label len }

private def shortKuPrimitives : CryptoPrimitives :=
  { testPrimitives with
    hkdfExpandLabel := fun secret label len =>
      if label = "quic ku" then .ok (List.replicate (len - 1) 0)
      else testPrimitives.hkdfExpandLabel secret label len }

def sendStateCases : List CheckCase :=
  let initState := PacketSendState.init a5Keys
  let sAesLimitMinus1 : PacketSendState :=
    { keys := clientInitialKeys, phase := false, encrypted := 2 ^ 23 - 1 }
  let sAesLimit : PacketSendState :=
    { keys := clientInitialKeys, phase := false, encrypted := 2 ^ 23 }
  let sChaMinus1 : PacketSendState :=
    { keys := a5Keys, phase := true, encrypted := 2 ^ 62 - 1 }
  let sChaAtLimit : PacketSendState :=
    { keys := a5Keys, phase := true, encrypted := 2 ^ 62 }
  let sUpdateFalse : PacketSendState := { keys := a5Keys, phase := false, encrypted := 5 }
  let sUpdateTrue : PacketSendState := { keys := a5Keys, phase := true, encrypted := 9 }
  let sBadKey : PacketSendState :=
    { keys := { a5Keys with key := List.replicate 31 (0 : UInt8) },
      phase := false, encrypted := 0 }
  [ checkEq "init" { keys := a5Keys, phase := false, encrypted := 0 } initState
  , checkEq "seal/success-increments" (okSend (a5Ciphertext, { initState with encrypted := 1 }))
      (sealWithSendState testPrimitives initState 654360564 a5Header a5Plaintext)
  , checkEq "seal/chacha-limit-minus-1"
      (okSend (a5Ciphertext, { sChaMinus1 with encrypted := 2 ^ 62 }))
      (sealWithSendState testPrimitives sChaMinus1 654360564 a5Header a5Plaintext)
  , checkEq "seal/chacha-at-limit" (errSend .confidentialityLimitExceeded)
      (sealWithSendState testPrimitives sChaAtLimit 654360564 a5Header a5Plaintext)
  , checkEq "seal/aes-limit-minus-1" (expectedAesSeal sAesLimitMinus1 5 [] [0x01])
      (sealWithSendState testPrimitives sAesLimitMinus1 5 [] [0x01])
  , checkEq "seal/aes-at-limit" (errSend .confidentialityLimitExceeded)
      (sealWithSendState testPrimitives sAesLimit 5 [] [0x01])
  , checkEq "seal/error-propagates" (errSend (.crypto .invalidKeyLength))
      (sealWithSendState testPrimitives sBadKey 654360564 a5Header a5Plaintext)
  , checkEq "start-key-update/false-to-true"
      (okStart { keys := a5UpdatedKeys, phase := true, encrypted := 0 })
      (startKeyUpdate testPrimitives sUpdateFalse)
  , checkEq "start-key-update/true-to-false"
      (okStart { keys := a5UpdatedKeys, phase := false, encrypted := 0 })
      (startKeyUpdate testPrimitives sUpdateTrue)
  , checkEq "start-key-update/hp-key-preserved" true
      (match startKeyUpdate testPrimitives sUpdateFalse with
       | .ok s' => s'.keys.hpKey == a5Hp && s'.keys.algorithm == .chacha20Poly1305
       | .error _ => false)
  , checkEq "start-key-update/error-propagates" (errStart (.crypto .invalidOutputLength))
      (startKeyUpdate failingKuPrimitives sUpdateFalse)
  , checkEq "start-key-update/short-ku-secret" (errStart (.crypto .invalidSecretLength))
      (startKeyUpdate shortKuPrimitives sUpdateFalse)
  ]

def integrityStateCases : List CheckCase :=
  [ checkEq "aes128/at-limit" (errIntegrity .integrityLimitExceeded)
      (recordIntegrityFailure { algorithm := .aes128Gcm, failed := 2 ^ 52 })
  , checkEq "aes128/limit-minus-1"
      (okIntegrity { algorithm := .aes128Gcm, failed := 2 ^ 52 })
      (recordIntegrityFailure { algorithm := .aes128Gcm, failed := 2 ^ 52 - 1 })
  , checkEq "aes128/zero"
      (okIntegrity { algorithm := .aes128Gcm, failed := 1 })
      (recordIntegrityFailure { algorithm := .aes128Gcm, failed := 0 })
  , checkEq "chacha20/at-limit" (errIntegrity .integrityLimitExceeded)
      (recordIntegrityFailure { algorithm := .chacha20Poly1305, failed := 2 ^ 36 })
  , checkEq "chacha20/limit-minus-1"
      (okIntegrity { algorithm := .chacha20Poly1305, failed := 2 ^ 36 })
      (recordIntegrityFailure { algorithm := .chacha20Poly1305, failed := 2 ^ 36 - 1 })
  ]

def groups : List CheckGroup :=
  [ { name := "protection/rfc9001-a2", cases := a2Cases }
  , { name := "protection/rfc9001-a3", cases := a3Cases }
  , { name := "protection/rfc9001-a5", cases := a5Cases }
  , { name := "protection/header-round-trip", cases := headerRoundTripCases }
  , { name := "protection/payload-round-trip", cases := payloadRoundTripCases }
  , { name := "protection/header-malformed", cases := headerMalformedCases }
  , { name := "protection/payload-malformed", cases := payloadMalformedCases }
  , { name := "protection/send-state", cases := sendStateCases }
  , { name := "protection/integrity-state", cases := integrityStateCases }
  ]

end Protection
end Vectors
end QuicCheck
