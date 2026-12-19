import QuicCrypto
import Check
import Contracts.Support

/-!
# HKDF-SHA256 behavior

`QuicCrypto.hkdfExtract`, `QuicCrypto.hkdfExpand`, and `QuicCrypto.hkdfExpandLabel` produce the
RFC 5869 and RFC 9001 Appendix A byte sequences, the RFC 8446 labeled-expansion encoding, and
the 8160-byte output and 249-byte label limits with `CryptoError.invalidOutputLength`
refusals beside valid controls.
-/

namespace QuicCryptoCheck
namespace Contracts
namespace Hkdf

open Quic
open QuicCryptoCheck.Contracts.Support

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

private def label249 : String := String.ofList (List.replicate 249 'a')
private def label250 : String := String.ofList (List.replicate 250 'a')

private def rfc5869Cases : List CheckCase :=
  [ checkResultEq "rfc5869/case1/extract" (.ok prk1)
      (QuicCrypto.hkdfExtract salt1 ikm1)
  , checkResultEq "rfc5869/case1/expand" (.ok okm1)
      (QuicCrypto.hkdfExpand prk1 info1 42)
  , checkResultEq "rfc5869/case2/extract" (.ok prk2)
      (QuicCrypto.hkdfExtract salt2 ikm2)
  , checkResultEq "rfc5869/case2/expand" (.ok okm2)
      (QuicCrypto.hkdfExpand prk2 info2 82)
  , checkResultEq "rfc5869/case3/extract-empty-salt" (.ok prk3)
      (QuicCrypto.hkdfExtract [] ikm1)
  , checkResultEq "rfc5869/case3/expand-empty-info" (.ok okm3)
      (QuicCrypto.hkdfExpand prk3 [] 42)
  ]

private def a1Cases : List CheckCase :=
  [ checkResultEq "a.1/initial-secret" (.ok a1InitialSecret)
      (QuicCrypto.hkdfExtract a1InitialSalt a1Cid)
  , checkResultEq "a.1/client-initial-secret" (.ok a1ClientSecret)
      (QuicCrypto.hkdfExpandLabel a1InitialSecret "client in" 32)
  , checkResultEq "a.1/server-initial-secret" (.ok a1ServerSecret)
      (QuicCrypto.hkdfExpandLabel a1InitialSecret "server in" 32)
  , checkResultEq "a.1/client-key" (.ok a1ClientKey)
      (QuicCrypto.hkdfExpandLabel a1ClientSecret "quic key" 16)
  , checkResultEq "a.1/client-iv" (.ok a1ClientIv)
      (QuicCrypto.hkdfExpandLabel a1ClientSecret "quic iv" 12)
  , checkResultEq "a.1/client-hp" (.ok a1ClientHp)
      (QuicCrypto.hkdfExpandLabel a1ClientSecret "quic hp" 16)
  , checkResultEq "a.1/server-key" (.ok a1ServerKey)
      (QuicCrypto.hkdfExpandLabel a1ServerSecret "quic key" 16)
  , checkResultEq "a.1/server-iv" (.ok a1ServerIv)
      (QuicCrypto.hkdfExpandLabel a1ServerSecret "quic iv" 12)
  , checkResultEq "a.1/server-hp" (.ok a1ServerHp)
      (QuicCrypto.hkdfExpandLabel a1ServerSecret "quic hp" 16)
  ]

private def a5Cases : List CheckCase :=
  [ checkResultEq "a.5/key" (.ok a5Key)
      (QuicCrypto.hkdfExpandLabel a5Secret "quic key" 32)
  , checkResultEq "a.5/iv" (.ok a5Iv)
      (QuicCrypto.hkdfExpandLabel a5Secret "quic iv" 12)
  , checkResultEq "a.5/hp" (.ok a5Hp)
      (QuicCrypto.hkdfExpandLabel a5Secret "quic hp" 32)
  , checkResultEq "a.5/ku" (.ok a5Ku)
      (QuicCrypto.hkdfExpandLabel a5Secret "quic ku" 32)
  ]

private def encodingCases : List CheckCase :=
  [ checkResultEq "encoding/client-in/label" (.ok a1ClientSecret)
      (QuicCrypto.hkdfExpandLabel a1InitialSecret "client in" 32)
  , checkResultEq "encoding/client-in/expand"
      (.ok a1ClientSecret)
      (QuicCrypto.hkdfExpand a1InitialSecret
        (hb "00200f746c73313320636c69656e7420696e00") 32)
  , checkResultEq "encoding/quic-ku/label" (.ok a5Ku)
      (QuicCrypto.hkdfExpandLabel a5Secret "quic ku" 32)
  , checkResultEq "encoding/quic-ku/expand" (.ok a5Ku)
      (QuicCrypto.hkdfExpand a5Secret
        (hb "00200d746c7331332071756963206b7500") 32)
  ]

private def limitCases : List CheckCase :=
  [ checkResultEq "limits/expand/zero" (.ok [])
      (QuicCrypto.hkdfExpand prk1 [] 0)
  , checkEq "limits/expand/max-8160" (some 8160)
      (resultLength (QuicCrypto.hkdfExpand prk1 [] 8160))
  , checkResultEq "limits/expand/reject-8161" (.error .invalidOutputLength)
      (QuicCrypto.hkdfExpand prk1 [] 8161)
  , checkResultEq "limits/expand/valid-control-after-reject" (.ok okm1)
      (QuicCrypto.hkdfExpand prk1 info1 42)
  , checkResultEq "limits/label/zero" (.ok [])
      (QuicCrypto.hkdfExpandLabel prk1 "quic key" 0)
  , checkEq "limits/label/max-8160" (some 8160)
      (resultLength (QuicCrypto.hkdfExpandLabel prk1 "quic key" 8160))
  , checkResultEq "limits/label/reject-8161" (.error .invalidOutputLength)
      (QuicCrypto.hkdfExpandLabel prk1 "quic key" 8161)
  , checkEq "limits/label/249-byte-control" (some 16)
      (resultLength (QuicCrypto.hkdfExpandLabel prk1 label249 16))
  , checkResultEq "limits/label/reject-250-byte" (.error .invalidOutputLength)
      (QuicCrypto.hkdfExpandLabel prk1 label250 16)
  , checkEq "limits/label/valid-control-after-reject" (some 16)
      (resultLength (QuicCrypto.hkdfExpandLabel prk1 "quic key" 16))
  ]

def hkdfCases : List CheckCase :=
  rfc5869Cases ++ a1Cases ++ a5Cases ++ encodingCases ++ limitCases

def groups : List CheckGroup :=
  [ { name := "contract/hkdf1", cases := hkdfCases } ]

end Hkdf
end Contracts
end QuicCryptoCheck
