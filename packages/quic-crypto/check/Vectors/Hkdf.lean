import QuicCrypto
import Check
import Vectors.Support

/-!
# HKDF-SHA256 check vectors

RFC 5869 cases 1–3, the 8160-byte output and 249-byte label limits paired with valid controls,
and the RFC 9001 Appendix A.1 initial-secret and Appendix A.5 key-update label derivations.
-/

namespace QuicCryptoCheck
namespace Vectors
namespace Hkdf

open Quic
open QuicCrypto
open Support

private def hb (s : String) : Bytes := hexBytes s

private def ikm1 : Bytes := repeatByte 22 0x0b
private def salt1 : Bytes := hb "000102030405060708090a0b0c"
private def info1 : Bytes := hb "f0f1f2f3f4f5f6f7f8f9"
private def prk1 : Bytes :=
  hb "077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5"
private def okm1 : Bytes :=
  hb "3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865"

private def ikm2 : Bytes := bytesRange 0 80
private def salt2 : Bytes := bytesRange 96 80
private def info2 : Bytes := bytesRange 176 80
private def prk2 : Bytes :=
  hb "06a6b88c5853361a06104c9ceb35b45cef760014904671014a193f40c15fc244"
private def okm2 : Bytes :=
  hb ("b11e398dc80327a1c8e7f78c596a49344f012eda2d4efad8a050cc4c19afa97c" ++
      "59045a99cac7827271cb41c65e590e09da3275600c2f09b8367793a9aca3db71" ++
      "cc30c58179ec3e87c14c01d5c1f3434f1d87")

private def prk3 : Bytes :=
  hb "19ef24a32c717b167f33a91d6f648bdf96596776afdb6377ac434c1c293ccb04"
private def okm3 : Bytes :=
  hb "8da4e775a563c18f715f802a063c5a31b8a11f5c5ee1879ec3454e5f3c738d2d9d201395faa4b61a96c8"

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

def rfc5869Cases : List CheckCase :=
  [ checkOkHex "extract/case1" (hexOfBytes prk1) (hkdfExtract salt1 ikm1)
  , checkOkHex "expand/case1" (hexOfBytes okm1) (hkdfExpand prk1 info1 42)
  , checkOkHex "extract/case2" (hexOfBytes prk2) (hkdfExtract salt2 ikm2)
  , checkOkHex "expand/case2" (hexOfBytes okm2) (hkdfExpand prk2 info2 82)
  , checkOkHex "extract/case3-empty-salt" (hexOfBytes prk3) (hkdfExtract [] ikm1)
  , checkOkHex "expand/case3-empty-info" (hexOfBytes okm3) (hkdfExpand prk3 [] 42)
  ]

private def label249 : String := String.ofList (List.replicate 249 'a')
private def label250 : String := String.ofList (List.replicate 250 'a')

def limitCases : List CheckCase :=
  [ checkOkHex "expand/zero-length" "" (hkdfExpand prk1 [] 0)
  , checkResultSize "expand/max-8160" 8160 (hkdfExpand prk1 [] 8160)
  , checkErr "expand/reject-8161" .invalidOutputLength (hkdfExpand prk1 [] 8161)
  , checkOkHex "label/zero-length" "" (hkdfExpandLabel prk1 "quic key" 0)
  , checkResultSize "label/max-8160" 8160 (hkdfExpandLabel prk1 "quic key" 8160)
  , checkErr "label/reject-8161" .invalidOutputLength (hkdfExpandLabel prk1 "quic key" 8161)
  , checkResultSize "label/249-bytes" 16 (hkdfExpandLabel prk1 label249 16)
  , checkErr "label/reject-250-bytes" .invalidOutputLength
      (hkdfExpandLabel prk1 label250 16)
  ]

def rfc9001LabelCases : List CheckCase :=
  [ checkOkHex "a.1/client-in-encoded"
      (hexOfBytes a1ClientSecret)
      (hkdfExpand a1InitialSecret (hb "00200f746c73313320636c69656e7420696e00") 32)
  , checkOkHex "a.1/server-in-encoded"
      (hexOfBytes a1ServerSecret)
      (hkdfExpand a1InitialSecret (hb "00200f746c7331332073657276657220696e00") 32)
  , checkOkHex "a.1/quic-key-encoded"
      (hexOfBytes a1ClientKey)
      (hkdfExpand a1ClientSecret (hb "00100e746c7331332071756963206b657900") 16)
  , checkOkHex "a.1/quic-iv-encoded"
      (hexOfBytes a1ClientIv)
      (hkdfExpand a1ClientSecret (hb "000c0d746c733133207175696320697600") 12)
  , checkOkHex "a.1/quic-hp-encoded"
      (hexOfBytes a1ClientHp)
      (hkdfExpand a1ClientSecret (hb "00100d746c733133207175696320687000") 16)
  , checkOkHex "a.5/quic-ku-encoded"
      (hexOfBytes a5Ku)
      (hkdfExpand a5Secret (hb "00200d746c7331332071756963206b7500") 32)
  ]

def a1Cases : List CheckCase :=
  [ checkOkHex "initial-secret"
      (hexOfBytes a1InitialSecret)
      (hkdfExtract a1InitialSalt a1Cid)
  , checkOkHex "client-initial-secret"
      (hexOfBytes a1ClientSecret)
      (hkdfExpandLabel a1InitialSecret "client in" 32)
  , checkOkHex "client-key"
      (hexOfBytes a1ClientKey)
      (hkdfExpandLabel a1ClientSecret "quic key" 16)
  , checkOkHex "client-iv"
      (hexOfBytes a1ClientIv)
      (hkdfExpandLabel a1ClientSecret "quic iv" 12)
  , checkOkHex "client-hp"
      (hexOfBytes a1ClientHp)
      (hkdfExpandLabel a1ClientSecret "quic hp" 16)
  , checkOkHex "server-initial-secret"
      (hexOfBytes a1ServerSecret)
      (hkdfExpandLabel a1InitialSecret "server in" 32)
  , checkOkHex "server-key"
      (hexOfBytes a1ServerKey)
      (hkdfExpandLabel a1ServerSecret "quic key" 16)
  , checkOkHex "server-iv"
      (hexOfBytes a1ServerIv)
      (hkdfExpandLabel a1ServerSecret "quic iv" 12)
  , checkOkHex "server-hp"
      (hexOfBytes a1ServerHp)
      (hkdfExpandLabel a1ServerSecret "quic hp" 16)
  ]

def a5Cases : List CheckCase :=
  [ checkOkHex "key" (hexOfBytes a5Key) (hkdfExpandLabel a5Secret "quic key" 32)
  , checkOkHex "iv" (hexOfBytes a5Iv) (hkdfExpandLabel a5Secret "quic iv" 12)
  , checkOkHex "hp" (hexOfBytes a5Hp) (hkdfExpandLabel a5Secret "quic hp" 32)
  , checkOkHex "ku" (hexOfBytes a5Ku) (hkdfExpandLabel a5Secret "quic ku" 32)
  ]

def groups : List CheckGroup :=
  [ { name := "hkdf/rfc5869", cases := rfc5869Cases }
  , { name := "hkdf/limits", cases := limitCases }
  , { name := "hkdf/rfc9001-labels", cases := rfc9001LabelCases }
  , { name := "hkdf/rfc9001-a1", cases := a1Cases }
  , { name := "hkdf/rfc9001-a5", cases := a5Cases }
  ]

end Hkdf
end Vectors
end QuicCryptoCheck
