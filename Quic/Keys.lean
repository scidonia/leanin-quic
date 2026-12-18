import Quic.Crypto

/-!
# Packet protection key schedule (RFC 9001 §5.1–§5.2, §5.4, §6)

The key schedule derives packet protection keys from the RFC 9001 §5.2 Initial salt and
Destination Connection ID for Initial packets, and from a TLS traffic secret for all other
encryption levels. `deriveKeyIv` and `derivePacketKeys` expand `"quic key"`, `"quic iv"`, and
`"quic hp"` with fixed algorithm sizes and validate both the secret and the primitive outputs.
`updateKeys` derives the next key and IV from the `"quic ku"` label while preserving the
header-protection key and algorithm (RFC 9001 §5.4, §6).
-/

namespace Quic

/-- The direction of a packet-protection key. -/
inductive Direction where
  | client
  | server
  deriving Repr, DecidableEq, BEq

/-- Packet-protection key material for one direction and encryption level. -/
structure PacketKeys where
  algorithm : AeadAlgorithm
  secret : Bytes
  key : Bytes
  iv : Bytes
  hpKey : Bytes
  deriving Repr, DecidableEq, BEq

/-- The RFC 9001 §5.2 Initial salt for QUIC version 1. -/
def initialSalt : Bytes :=
  [0x38, 0x76, 0x2c, 0xf7, 0xf5, 0x59, 0x34, 0xb3, 0x4d, 0x17,
   0x9a, 0xe6, 0xa4, 0xc8, 0x0c, 0xad, 0xcc, 0xbb, 0x7f, 0x0a]

/-- Length of a SHA-256 traffic secret in bytes. -/
def secretLength : Nat := 32

/-- Derive the initial secret from the client's Destination Connection ID (RFC 9001 §5.2).

Refuses a connection ID longer than 20 bytes with `.invalidCidLength`; otherwise calls
HKDF-Extract with `initialSalt` and the connection ID and validates that the result is
`secretLength` bytes, propagating primitive errors unchanged. -/
def initialSecret (prim : CryptoPrimitives) (dcid : Bytes) : Except CryptoError Bytes :=
  if dcid.length > 20 then .error .invalidCidLength
  else
    match prim.hkdfExtract initialSalt dcid with
    | .error e => .error e
    | .ok secret =>
        if secret.length ≠ secretLength then .error .invalidSecretLength
        else .ok secret

/-- Derive the client or server initial secret from the Initial PRK (RFC 9001 §5.2).

Refuses a malformed initial or direction secret with `.invalidSecretLength`,
validating the HKDF-Expand-Label result against `secretLength` and propagating primitive
errors unchanged. -/
def initialDirectionSecret (prim : CryptoPrimitives) (dcid : Bytes) (dir : Direction) :
    Except CryptoError Bytes :=
  match initialSecret prim dcid with
  | .error e => .error e
  | .ok secret =>
      let label := match dir with
        | .client => "client in"
        | .server => "server in"
      match prim.hkdfExpandLabel secret label secretLength with
      | .error e => .error e
      | .ok out =>
          if out.length ≠ secretLength then .error .invalidSecretLength
          else .ok out

/-- Derive the AEAD key and IV from a 32-byte traffic secret (RFC 9001 §5.1).

Refuses a secret whose length is not 32 with `.invalidSecretLength`, validates the derived
key and IV lengths, and propagates primitive errors unchanged. -/
def deriveKeyIv (prim : CryptoPrimitives) (alg : AeadAlgorithm) (secret : Bytes) :
    Except CryptoError (Bytes × Bytes) :=
  if secret.length ≠ secretLength then .error .invalidSecretLength
  else
    match prim.hkdfExpandLabel secret "quic key" alg.keyLength with
    | .error e => .error e
    | .ok key =>
        if key.length ≠ alg.keyLength then .error .invalidKeyLength
        else
          match prim.hkdfExpandLabel secret "quic iv" alg.ivLength with
          | .error e => .error e
          | .ok iv =>
              if iv.length ≠ alg.ivLength then .error .invalidIvLength
              else .ok (key, iv)

/-- Derive packet-protection key material from a 32-byte traffic secret (RFC 9001 §5.1). -/
def derivePacketKeys (prim : CryptoPrimitives) (alg : AeadAlgorithm) (secret : Bytes) :
    Except CryptoError PacketKeys :=
  match deriveKeyIv prim alg secret with
  | .error e => .error e
  | .ok (key, iv) =>
      match prim.hkdfExpandLabel secret "quic hp" alg.hpKeyLength with
      | .error e => .error e
      | .ok hpKey =>
          if hpKey.length ≠ alg.hpKeyLength then .error .invalidHpKeyLength
          else
            .ok { algorithm := alg, secret := secret, key := key, iv := iv, hpKey := hpKey }

/-- Derive Initial packet protection keys for one direction (RFC 9001 §5.2). -/
def deriveInitialKeys (prim : CryptoPrimitives) (dcid : Bytes) (dir : Direction) :
    Except CryptoError PacketKeys :=
  match initialDirectionSecret prim dcid dir with
  | .error e => .error e
  | .ok secret => derivePacketKeys prim .aes128Gcm secret

/-- Derive the next key and IV from `keys.secret` using the `"quic ku"` label (RFC 9001 §6).

The header-protection key and algorithm are preserved unchanged (RFC 9001 §5.4). -/
def updateKeys (prim : CryptoPrimitives) (keys : PacketKeys) :
    Except CryptoError PacketKeys :=
  match prim.hkdfExpandLabel keys.secret "quic ku" secretLength with
  | .error e => .error e
  | .ok secret =>
      if secret.length ≠ secretLength then .error .invalidSecretLength
      else
        match deriveKeyIv prim keys.algorithm secret with
        | .error e => .error e
        | .ok (key, iv) =>
            .ok { keys with secret := secret, key := key, iv := iv }

end Quic
