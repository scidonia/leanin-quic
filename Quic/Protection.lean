import Quic.Keys

/-!
# Packet protection, header protection, key phases, and usage limits (RFC 9001 §5–§6)

`headerProtectionSample` extracts the 16-byte ciphertext sample four bytes after the
packet-number offset (RFC 9001 §5.4.2). `computeHeaderMask` validates the header-protection key
and asks the injected primitive interface for the 5-byte mask; `applyHeaderMask` and
`removeHeaderMask` mask or unmask the low bits of the first byte and the truncated packet-number
field using the RFC 9001 §5.4.1 long/short header rules.

`applyHeaderProtection` and `removeHeaderProtection` combine mask derivation with application or
removal. `sealPayload` and `openPayload` construct the RFC 9001 §5.3 nonce, validate key and IV
lengths, and call the AEAD seal/open primitives.

`PacketSendState` tracks the key phase and the number of encrypted packets under the current key:
`sealWithSendState` refuses at the RFC 9001 §6.6 confidentiality limit and advances the counter
on success, while `startKeyUpdate` derives the next key and IV and toggles the phase.
`IntegrityState` tracks failed authentications across a connection; `recordIntegrityFailure`
refuses once the RFC 9001 §6.6 integrity limit is reached.
-/

namespace Quic

/-- Extract the 16-byte header-protection sample starting four bytes after `pnOffset`
(RFC 9001 §5.4.2). Refuses packets too short to contain a complete sample. -/
def headerProtectionSample (pnOffset : Nat) (packet : Bytes) :
    Except ProtectionError Bytes :=
  if pnOffset + 4 + 16 ≤ packet.length then
    .ok ((packet.drop (pnOffset + 4)).take 16)
  else
    .error .insufficientSample

/-- The packet-number length encoded in the low two bits of a packet's first byte. -/
def protectedPacketNumberLength (first : UInt8) : Nat := first.toNat % 4 + 1

/-- XOR the low nibble (long header) or low five bits (short header) of the first byte with
the corresponding bits of the mask's first byte. The header-form bit is left unchanged. -/
def headerMaskFirstByte (first maskByte : UInt8) : UInt8 :=
  if first.toNat ≥ 0x80 then
    let low := (first.toNat % 16) ^^^ (maskByte.toNat % 16)
    UInt8.ofNat (first.toNat / 16 * 16 + low)
  else
    let low := (first.toNat % 32) ^^^ (maskByte.toNat % 32)
    UInt8.ofNat (first.toNat / 32 * 32 + low)

/-- XOR one byte at position `idx` with `v`; out-of-range indices leave the packet unchanged. -/
def headerMaskXorAt : Bytes → Nat → UInt8 → Bytes
  | [], _, _ => []
  | b :: bs, 0, v => (b ^^^ v) :: bs
  | b :: bs, n + 1, v => b :: headerMaskXorAt bs n v

/-- Apply the header-protection mask bytes `mask[1..n]` to the packet-number field starting at
`pnOffset` without reading or changing the first byte's header form. -/
def headerMaskXorPn (mask : Bytes) (pnOffset : Nat) (packet : Bytes) : Nat → Bytes
  | 0 => packet
  | n + 1 =>
      headerMaskXorAt (headerMaskXorPn mask pnOffset packet n) (pnOffset + n) (mask.getD (n + 1) 0)

/-- Apply the first-byte mask without altering the rest of the packet. -/
def headerMaskHead (maskByte : UInt8) (packet : Bytes) : Bytes :=
  match packet with
  | [] => []
  | b :: bs => headerMaskFirstByte b maskByte :: bs

/-- Derive the 5-byte header-protection mask for a packet (RFC 9001 §5.4). Refuses a packet
number offset below 1, a header-protection key whose length does not match the algorithm, a
packet too short for the sample, primitive errors, and a mask that is not 5 bytes long. -/
def computeHeaderMask (prim : CryptoPrimitives) (keys : PacketKeys)
    (pnOffset : Nat) (packet : Bytes) : Except ProtectionError Bytes :=
  if pnOffset < 1 then .error .invalidPacketNumberOffset
  else if keys.hpKey.length ≠ keys.algorithm.hpKeyLength then
    .error (.crypto .invalidHpKeyLength)
  else
    match headerProtectionSample pnOffset packet with
    | .error e => .error e
    | .ok sample =>
        match prim.headerMask keys.algorithm keys.hpKey sample with
        | .error e => .error (.crypto e)
        | .ok mask =>
            if mask.length ≠ 5 then .error .invalidMaskLength
            else .ok mask

/-- Apply the 5-byte header-protection mask to a packet (RFC 9001 §5.4.1). Refuses a mask that
is not 5 bytes long, a packet number offset below 1, and a packet too short to contain the
four-byte packet-number window. -/
def applyHeaderMask (pnOffset : Nat) (mask : Bytes) (packet : Bytes) :
    Except ProtectionError Bytes :=
  if mask.length ≠ 5 then .error .invalidMaskLength
  else if pnOffset < 1 then .error .invalidPacketNumberOffset
  else if packet.length < pnOffset + 4 then .error .truncated
  else
    match packet with
    | [] => .error .truncated
    | b :: bs =>
        let pnLength := protectedPacketNumberLength b
        let maskedPn := headerMaskXorPn mask pnOffset (b :: bs) pnLength
        .ok (headerMaskHead (mask.getD 0 0) maskedPn)

/-- Remove the 5-byte header-protection mask from a protected packet (RFC 9001 §5.4.1). The
first byte is unmasked before the packet-number length is read. Refuses a mask that is not
5 bytes long, a packet number offset below 1, and a packet too short to contain the four-byte
packet-number window. -/
def removeHeaderMask (pnOffset : Nat) (mask : Bytes) (packet : Bytes) :
    Except ProtectionError Bytes :=
  if mask.length ≠ 5 then .error .invalidMaskLength
  else if pnOffset < 1 then .error .invalidPacketNumberOffset
  else if packet.length < pnOffset + 4 then .error .truncated
  else
    match packet with
    | [] => .error .truncated
    | b :: bs =>
        let unmaskedHead := headerMaskFirstByte b (mask.getD 0 0)
        let pnLength := protectedPacketNumberLength unmaskedHead
        .ok (headerMaskXorPn mask pnOffset (unmaskedHead :: bs) pnLength)

/-- Compute and apply header protection to a packet (RFC 9001 §5.4). -/
def applyHeaderProtection (prim : CryptoPrimitives) (keys : PacketKeys)
    (pnOffset : Nat) (packet : Bytes) : Except ProtectionError Bytes :=
  match computeHeaderMask prim keys pnOffset packet with
  | .error e => .error e
  | .ok mask => applyHeaderMask pnOffset mask packet

/-- Compute the mask from a protected packet and remove header protection (RFC 9001 §5.4). -/
def removeHeaderProtection (prim : CryptoPrimitives) (keys : PacketKeys)
    (pnOffset : Nat) (packet : Bytes) : Except ProtectionError Bytes :=
  match computeHeaderMask prim keys pnOffset packet with
  | .error e => .error e
  | .ok mask => removeHeaderMask pnOffset mask packet

/-- Seal a packet payload with the AEAD algorithm and packet-number nonce (RFC 9001 §5.3). -/
def sealPayload (prim : CryptoPrimitives) (keys : PacketKeys) (packetNumber : Nat)
    (aad plaintext : Bytes) : Except CryptoError Bytes :=
  if keys.key.length ≠ keys.algorithm.keyLength then .error .invalidKeyLength
  else if keys.iv.length ≠ keys.algorithm.ivLength then .error .invalidIvLength
  else
    match makeNonce keys.iv packetNumber with
    | .error e => .error e
    | .ok nonce => prim.aeadSeal keys.algorithm keys.key nonce aad plaintext

/-- Open a protected packet payload with the AEAD algorithm and packet-number nonce
(RFC 9001 §5.3). Refuses ciphertext shorter than the implicit authentication tag. -/
def openPayload (prim : CryptoPrimitives) (keys : PacketKeys) (packetNumber : Nat)
    (aad ciphertext : Bytes) : Except CryptoError Bytes :=
  if keys.key.length ≠ keys.algorithm.keyLength then .error .invalidKeyLength
  else if keys.iv.length ≠ keys.algorithm.ivLength then .error .invalidIvLength
  else if ciphertext.length < keys.algorithm.tagLength then .error .authenticationFailed
  else
    match makeNonce keys.iv packetNumber with
    | .error e => .error e
    | .ok nonce => prim.aeadOpen keys.algorithm keys.key nonce aad ciphertext

/-- Sending-side key phase and per-key encrypted-packet count. -/
structure PacketSendState where
  keys : PacketKeys
  phase : Bool
  encrypted : Nat
  deriving Repr, DecidableEq, BEq

/-- Initial send state: key phase zero with no encrypted packets under the current key. -/
def PacketSendState.init (keys : PacketKeys) : PacketSendState :=
  { keys := keys, phase := false, encrypted := 0 }

/-- Seal a payload from a send state, refusing at the confidentiality limit and advancing the
encrypted-packet count on success (RFC 9001 §6.6). -/
def sealWithSendState (prim : CryptoPrimitives) (s : PacketSendState) (packetNumber : Nat)
    (aad plaintext : Bytes) : Except ProtectionError (Bytes × PacketSendState) :=
  if s.keys.algorithm.confidentialityLimit ≤ s.encrypted then
    .error .confidentialityLimitExceeded
  else
    match sealPayload prim s.keys packetNumber aad plaintext with
    | .error e => .error (.crypto e)
    | .ok ciphertext => .ok (ciphertext, { s with encrypted := s.encrypted + 1 })

/-- Derive the next packet protection keys with `"quic ku"`, toggle the key phase, and reset
the encrypted-packet counter (RFC 9001 §6.1/§6.4). -/
def startKeyUpdate (prim : CryptoPrimitives) (s : PacketSendState) :
    Except ProtectionError PacketSendState :=
  match updateKeys prim s.keys with
  | .error e => .error (.crypto e)
  | .ok keys => .ok { s with keys := keys, phase := !s.phase, encrypted := 0 }

/-- Connection-wide integrity-failure accounting for one AEAD algorithm (RFC 9001 §6.6). -/
structure IntegrityState where
  algorithm : AeadAlgorithm
  failed : Nat
  deriving Repr, DecidableEq, BEq

/-- Record a failed authentication, refusing once the failure count would exceed the AEAD
integrity limit (RFC 9001 §6.6). -/
def recordIntegrityFailure (s : IntegrityState) :
    Except ProtectionError IntegrityState :=
  if s.failed + 1 > s.algorithm.integrityLimit then
    .error .integrityLimitExceeded
  else
    .ok { s with failed := s.failed + 1 }

end Quic
