import QuicCrypto
import Check
import Vectors.Support

/-!
# Header-protection block check vectors

FIPS-197 AES-128 and AES-256 single-block ECB vectors, the RFC 8439 §2.3.2 ChaCha20 block
vector, the RFC 9001 Appendix A.2 AES-ECB and Appendix A.5 ChaCha20 header-mask prefixes, and
key, block, and nonce length refusals paired with valid controls.
-/

namespace QuicCryptoCheck
namespace Vectors
namespace HeaderBlock

open Quic
open Support

private def hb (s : String) : Bytes := hexBytes s

private def fipsKey128 : Bytes := hb "000102030405060708090a0b0c0d0e0f"
private def fipsKey256 : Bytes :=
  hb "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"
private def fipsBlock : Bytes := hb "00112233445566778899aabbccddeeff"
private def fipsCipher128 : String := "69c4e0d86a7b0430d8cdb78070b4c55a"
private def fipsCipher256 : String := "8ea2b7ca516745bfeafc49904b496089"

private def a1ClientHp : Bytes := hb "9f50449e04a0e810283a1e9933adedd2"
private def a2Sample : Bytes := hb "d1b1c98dd7689fb8ec11d242b123dc9b"
private def a2Mask : String := "437b9aec36"

private def chachaKey : Bytes :=
  hb "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"
private def chachaNonce : Bytes := hb "000000090000004a00000000"
private def chachaBlockExpected : String :=
  "10f1e7e4d13b5915500fdd1fa32071c4c7d1f4c733c068030422aa9ac3d46c4e" ++
  "d2826446079faa0914c2d705d98b02a2b5129cd1de164eb9cbd083e8a2503c4e"

private def a5Hp : Bytes :=
  hb "25a282b9e82f06f21f488917a4fc8f1b73573685608597d0efcb076b0ab7a7a4"
private def a5Sample : Bytes := hb "5e5cd55c41f69080575d7999c25a5bfb"
private def a5Mask : String := "aefefe7d03"

private def aesEcbCases : List CheckCase :=
  let block128 := QuicCrypto.aesEcbEncryptBlock fipsKey128 fipsBlock
  let block256 := QuicCrypto.aesEcbEncryptBlock fipsKey256 fipsBlock
  let a2Block := QuicCrypto.aesEcbEncryptBlock a1ClientHp a2Sample
  [ checkResultSize "fips197-c1/length-16" 16 block128
  , checkOkHex "fips197-c1" fipsCipher128 block128
  , checkResultSize "fips197-c3/length-16" 16 block256
  , checkOkHex "fips197-c3" fipsCipher256 block256
  , checkBytesEq "a.2/mask-prefix" a2Mask (sliceBytes (okOrEmpty a2Block) 0 5)
  ]

private def aesEcbMalformedCases : List CheckCase :=
  [ checkOkHex "control/fips197-c1" fipsCipher128
      (QuicCrypto.aesEcbEncryptBlock fipsKey128 fipsBlock)
  , checkOkHex "control/fips197-c3" fipsCipher256
      (QuicCrypto.aesEcbEncryptBlock fipsKey256 fipsBlock)
  , checkErr "key/empty" .invalidKeyLength
      (QuicCrypto.aesEcbEncryptBlock [] fipsBlock)
  , checkErr "key/15-bytes" .invalidKeyLength
      (QuicCrypto.aesEcbEncryptBlock (sliceBytes fipsKey128 0 15) fipsBlock)
  , checkErr "key/17-bytes" .invalidKeyLength
      (QuicCrypto.aesEcbEncryptBlock (fipsKey128 ++ repeatByte 1 0) fipsBlock)
  , checkErr "key/31-bytes" .invalidKeyLength
      (QuicCrypto.aesEcbEncryptBlock (repeatByte 31 0) fipsBlock)
  , checkErr "key/33-bytes" .invalidKeyLength
      (QuicCrypto.aesEcbEncryptBlock (repeatByte 33 0) fipsBlock)
  , checkErr "block/empty" .invalidSampleLength
      (QuicCrypto.aesEcbEncryptBlock fipsKey128 [])
  , checkErr "block/15-bytes" .invalidSampleLength
      (QuicCrypto.aesEcbEncryptBlock fipsKey128 (sliceBytes fipsBlock 0 15))
  , checkErr "block/17-bytes" .invalidSampleLength
      (QuicCrypto.aesEcbEncryptBlock fipsKey128 (fipsBlock ++ repeatByte 1 0))
  , checkErr "precedence-key-before-block" .invalidKeyLength
      (QuicCrypto.aesEcbEncryptBlock (sliceBytes fipsKey128 0 15) [])
  ]

private def chachaCases : List CheckCase :=
  let blockResult := QuicCrypto.chacha20Block chachaKey chachaNonce 1
  let maskCounter := littleEndian32 a5Sample
  let maskNonce := sliceBytes a5Sample 4 12
  let maskResult := QuicCrypto.chacha20Block a5Hp maskNonce maskCounter
  let maskBlock := okOrEmpty maskResult
  [ checkResultSize "rfc8439-2-3-2/length-64" 64 blockResult
  , checkOkHex "rfc8439-2-3-2" chachaBlockExpected blockResult
  , checkResultSize "a.5/mask-block-length-64" 64 maskResult
  , checkBytesEq "a.5/mask-prefix" a5Mask (sliceBytes maskBlock 0 5)
  ]

private def chachaMalformedCases : List CheckCase :=
  [ checkOkHex "control/rfc8439" chachaBlockExpected
      (QuicCrypto.chacha20Block chachaKey chachaNonce 1)
  , checkErr "key/empty" .invalidKeyLength
      (QuicCrypto.chacha20Block [] chachaNonce 0)
  , checkErr "key/16-bytes" .invalidKeyLength
      (QuicCrypto.chacha20Block (repeatByte 16 0) chachaNonce 0)
  , checkErr "key/31-bytes" .invalidKeyLength
      (QuicCrypto.chacha20Block (sliceBytes chachaKey 0 31) chachaNonce 0)
  , checkErr "key/33-bytes" .invalidKeyLength
      (QuicCrypto.chacha20Block (chachaKey ++ repeatByte 1 0) chachaNonce 0)
  , checkErr "nonce/empty" .invalidIvLength
      (QuicCrypto.chacha20Block chachaKey [] 0)
  , checkErr "nonce/11-bytes" .invalidIvLength
      (QuicCrypto.chacha20Block chachaKey (sliceBytes chachaNonce 0 11) 0)
  , checkErr "nonce/13-bytes" .invalidIvLength
      (QuicCrypto.chacha20Block chachaKey (chachaNonce ++ repeatByte 1 0) 0)
  , checkErr "precedence-key-before-nonce" .invalidKeyLength
      (QuicCrypto.chacha20Block [] [] 0)
  ]

def groups : List CheckGroup :=
  [ { name := "hp/aes-ecb", cases := aesEcbCases }
  , { name := "hp/aes-ecb-malformed", cases := aesEcbMalformedCases }
  , { name := "hp/chacha20", cases := chachaCases }
  , { name := "hp/chacha20-malformed", cases := chachaMalformedCases }
  ]

end HeaderBlock
end Vectors
end QuicCryptoCheck
