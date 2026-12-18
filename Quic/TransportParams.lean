import Quic.Error
import Quic.Varint

/-!
# Transport parameters (RFC 9000 §18)

`TransportParameters` holds the QUIC v1 transport parameters of RFC 9000 §18 as optional fields.
`encodeTransportParameters` emits each present known parameter in ascending parameter-ID order,
using canonical varint IDs and lengths, and refuses structurally invalid values: connection IDs
longer than 20 bytes, a `stateless_reset_token` that is not 16 bytes, and a structurally malformed
`preferred_address` (addresses, ports, connection-ID length, or a stateless reset token that is
not 16 bytes). `decodeTransportParameters` is total: it refuses truncated input, non-canonical
varints, duplicate parameter IDs (including unknown ones), malformed value lengths, invalid fixed
lengths and invalid connection-ID lengths, and skips well-formed unknown parameters carrying a
valid varint length. A `preferred_address` value is decoded as the IPv4 address and port, IPv6
address and port, connection-ID length and connection ID, followed by exactly the 16-byte
stateless reset token; a missing, short, or extra trailing token fails. Role and forbidden-value
validation is deferred to Q4 and is not performed here.
-/

namespace Quic

/-- A server-preferred address transport parameter value (RFC 9000 §18.2). Addresses are raw
network-order bytes: `ipv4` is four bytes and `ipv6` is sixteen bytes. Ports are 16-bit values.
`connectionId` is a non-empty server connection ID of at most 20 bytes, and `statelessResetToken`
is the 16-byte stateless reset token that RFC 9000 §18.2 places after the connection ID. -/
structure PreferredAddress where
  ipv4 : Bytes
  ipv4Port : Nat
  ipv6 : Bytes
  ipv6Port : Nat
  connectionId : Bytes
  statelessResetToken : Bytes
  deriving Repr, DecidableEq, BEq

/-- The QUIC v1 transport parameters (RFC 9000 §18). Absent parameters are `none`;
`disableActiveMigration` is present when `true` (it carries a zero-length value). -/
structure TransportParameters where
  originalDestinationConnectionId : Option Bytes := none
  maxIdleTimeout : Option Varint := none
  statelessResetToken : Option Bytes := none
  maxUdpPayloadSize : Option Varint := none
  initialMaxData : Option Varint := none
  initialMaxStreamDataBidiLocal : Option Varint := none
  initialMaxStreamDataBidiRemote : Option Varint := none
  initialMaxStreamDataUni : Option Varint := none
  initialMaxStreamsBidi : Option Varint := none
  initialMaxStreamsUni : Option Varint := none
  ackDelayExponent : Option Varint := none
  maxAckDelay : Option Varint := none
  disableActiveMigration : Bool := false
  preferredAddress : Option PreferredAddress := none
  activeConnectionIdLimit : Option Varint := none
  initialSourceConnectionId : Option Bytes := none
  retrySourceConnectionId : Option Bytes := none
  deriving Repr, DecidableEq, BEq

/-- Encode a 16-bit port in network byte order. -/
def u16Bytes (n : Nat) : Bytes :=
  [Varint.byteOf (n / 256), Varint.byteOf (n % 256)]

/-- Decode a two-byte network-order port; any other byte-list shape yields 0 (callers split the
two port bytes before calling). -/
def u16OfBytes : Bytes → Nat
  | [hi, lo] => hi.toNat * 256 + lo.toNat
  | _ => 0

/-- Encode a preferred address as its transport parameter value bytes: IPv4 address and port,
IPv6 address and port, one-byte connection-ID length, connection ID, and the trailing 16-byte
stateless reset token. -/
def preferredAddressBytes (pa : PreferredAddress) : Bytes :=
  pa.ipv4 ++ (u16Bytes pa.ipv4Port ++ (pa.ipv6 ++ (u16Bytes pa.ipv6Port
    ++ ([Varint.byteOf pa.connectionId.length]
      ++ (pa.connectionId ++ pa.statelessResetToken)))))

/-- Structural validity of an optional connection ID: present values are at most 20 bytes. -/
def validCid (o : Option Bytes) : Bool :=
  match o with
  | none => true
  | some cid => decide (cid.length ≤ 20)

/-- Structural validity of an optional stateless reset token: present values are 16 bytes. -/
def validToken (o : Option Bytes) : Bool :=
  match o with
  | none => true
  | some tok => decide (tok.length = 16)

/-- Structural validity of a preferred address: 4/16-byte addresses, 16-bit ports, a non-empty
connection ID of at most 20 bytes, and a 16-byte stateless reset token. -/
def validPreferredAddress (pa : PreferredAddress) : Bool :=
  decide (pa.ipv4.length = 4) && decide (pa.ipv6.length = 16)
    && decide (pa.ipv4Port < 65536) && decide (pa.ipv6Port < 65536)
    && decide (1 ≤ pa.connectionId.length) && decide (pa.connectionId.length ≤ 20)
    && decide (pa.statelessResetToken.length = 16)

/-- Structural validity of an optional preferred address. -/
def validPreferredAddressOpt : Option PreferredAddress → Bool
  | none => true
  | some pa => validPreferredAddress pa

/-- Structural validity of a transport parameter set. -/
def structurallyValid (tp : TransportParameters) : Bool :=
  validCid tp.originalDestinationConnectionId
    && validToken tp.statelessResetToken
    && validPreferredAddressOpt tp.preferredAddress
    && validCid tp.initialSourceConnectionId
    && validCid tp.retrySourceConnectionId

/-- Typed refusal for a structurally invalid preferred address. -/
def preferredAddressError (pa : PreferredAddress) : CodecError :=
  if pa.ipv4.length ≠ 4 then .invalidLength
  else if pa.ipv6.length ≠ 16 then .invalidLength
  else if pa.ipv4Port ≥ 65536 then .invalidValue
  else if pa.ipv6Port ≥ 65536 then .invalidValue
  else if pa.connectionId.length = 0 || pa.connectionId.length > 20 then .invalidCidLength
  else if pa.statelessResetToken.length ≠ 16 then .invalidLength
  else .invalidValue

/-- The first structural refusal of a transport parameter set. -/
def validationError (tp : TransportParameters) : CodecError :=
  if !(validCid tp.originalDestinationConnectionId) then .invalidCidLength
  else if !(validToken tp.statelessResetToken) then .invalidLength
  else if !(validPreferredAddressOpt tp.preferredAddress) then
    match tp.preferredAddress with
    | some pa => preferredAddressError pa
    | none => .invalidValue
  else if !(validCid tp.initialSourceConnectionId) then .invalidCidLength
  else if !(validCid tp.retrySourceConnectionId) then .invalidCidLength
  else .invalidValue

/-- The present known parameters of `tp` as ascending `(id, value?)` blocks. Value bytes are the
wire bytes of each parameter's value; `none` marks an absent parameter. -/
def paramBlocks (tp : TransportParameters) : List (Varint × Option Bytes) :=
  [ (⟨0x00, by decide⟩, tp.originalDestinationConnectionId),
    (⟨0x01, by decide⟩, tp.maxIdleTimeout.map Varint.encode),
    (⟨0x02, by decide⟩, tp.statelessResetToken),
    (⟨0x03, by decide⟩, tp.maxUdpPayloadSize.map Varint.encode),
    (⟨0x04, by decide⟩, tp.initialMaxData.map Varint.encode),
    (⟨0x05, by decide⟩, tp.initialMaxStreamDataBidiLocal.map Varint.encode),
    (⟨0x06, by decide⟩, tp.initialMaxStreamDataBidiRemote.map Varint.encode),
    (⟨0x07, by decide⟩, tp.initialMaxStreamDataUni.map Varint.encode),
    (⟨0x08, by decide⟩, tp.initialMaxStreamsBidi.map Varint.encode),
    (⟨0x09, by decide⟩, tp.initialMaxStreamsUni.map Varint.encode),
    (⟨0x0a, by decide⟩, tp.ackDelayExponent.map Varint.encode),
    (⟨0x0b, by decide⟩, tp.maxAckDelay.map Varint.encode),
    (⟨0x0c, by decide⟩, if tp.disableActiveMigration then some [] else none),
    (⟨0x0d, by decide⟩, tp.preferredAddress.map preferredAddressBytes),
    (⟨0x0e, by decide⟩, tp.activeConnectionIdLimit.map Varint.encode),
    (⟨0x0f, by decide⟩, tp.initialSourceConnectionId),
    (⟨0x10, by decide⟩, tp.retrySourceConnectionId) ]

/-- Flatten `(id, value?)` blocks into present `(id, value)` raw parameter entries. -/
def encodeBlocks : List (Varint × Option Bytes) → List (Varint × Bytes)
  | [] => []
  | (id, v?) :: rest =>
      (match v? with
       | none => []
       | some v => [(id, v)]) ++ encodeBlocks rest

/-- The raw parameter entries of `tp`, in ascending parameter-ID order. -/
def toRaw (tp : TransportParameters) : List (Varint × Bytes) :=
  encodeBlocks (paramBlocks tp)

/-- Encode a list of raw parameter entries as `id || length || value` sequences, refusing value
lengths that do not fit in a 62-bit varint. -/
def encodeRawList : List (Varint × Bytes) → Except CodecError Bytes
  | [] => .ok []
  | (id, val) :: rest =>
      if h : val.length < 2 ^ 62 then
        match encodeRawList rest with
        | .error e => .error e
        | .ok tail =>
            .ok (Varint.encode id ++ (Varint.encode ⟨val.length, h⟩ ++ (val ++ tail)))
      else
        .error .overflow

/-- Encode a transport parameter set. Known present parameters are emitted in ascending ID
order; structurally invalid fields are refused with a typed `CodecError`. -/
def encodeTransportParameters (tp : TransportParameters) : Except CodecError Bytes :=
  if structurallyValid tp then encodeRawList (toRaw tp)
  else .error (validationError tp)

/-- Split off the first `n` bytes, or `none` when fewer are available. -/
def splitParamBytes (n : Nat) (bs : Bytes) : Option (Bytes × Bytes) :=
  if n ≤ bs.length then some (bs.take n, bs.drop n) else none

/-- Split off exactly `n` bytes, refusing truncation. -/
def splitParamExact (n : Nat) (bs : Bytes) : Except CodecError (Bytes × Bytes) :=
  match splitParamBytes n bs with
  | some p => .ok p
  | none => .error .truncated

/-- Fuel-driven decoding of a sequence of `id || length || value` raw parameter entries. A
declared length exceeding the remaining bytes is refused as truncated; non-canonical or truncated
varints carry their varint error. -/
def decodeRawListFuel : Nat → Bytes → Except CodecError (List (Varint × Bytes))
  | 0, bs => if bs = [] then .ok [] else .error .truncated
  | fuel + 1, bs =>
      match bs with
      | [] => .ok []
      | _ :: _ =>
          match Varint.decode bs with
          | .error e => .error e
          | .ok (id, r1) =>
              match Varint.decode r1 with
              | .error e => .error e
              | .ok (len, r2) =>
                  match splitParamExact len.value r2 with
                  | .error e => .error e
                  | .ok (val, rest) =>
                      match decodeRawListFuel fuel rest with
                      | .error e => .error e
                      | .ok entries => .ok ((id, val) :: entries)

/-- Decode a sequence of `id || length || value` raw parameter entries. Each parameter consumes
at least two bytes, so `bs.length + 1` fuel never truncates a well-formed input. -/
def decodeRawList (bs : Bytes) : Except CodecError (List (Varint × Bytes)) :=
  decodeRawListFuel (bs.length + 1) bs

/-- Refuse duplicate parameter IDs across all raw entries, including unknown IDs. -/
def checkRawDistinct (seen : List Nat) (entries : List (Varint × Bytes)) :
    Except CodecError Unit :=
  match entries with
  | [] => .ok ()
  | (id, _) :: rest =>
      if id.value ∈ seen then .error .duplicateParameter
      else checkRawDistinct (id.value :: seen) rest

/-- Find the value bytes of parameter `id` in raw entries. -/
def lookupRaw (id : Nat) : List (Varint × Bytes) → Option Bytes
  | [] => none
  | (pid, val) :: rest => if pid.value = id then some val else lookupRaw id rest

/-- Find the value bytes of parameter `id` in parameter blocks. -/
def lookupBlocks (id : Nat) : List (Varint × Option Bytes) → Option Bytes
  | [] => none
  | (pid, v?) :: rest => if pid.value = id then v? else lookupBlocks id rest

/-- Decode a value that must be exactly one canonical varint. -/
def decodeVarintExact (bs : Bytes) : Except CodecError Varint :=
  match Varint.decode bs with
  | .error e => .error e
  | .ok (v, rest) =>
      match rest with
      | [] => .ok v
      | _ => .error .invalidLength

/-- Decode an optional connection-ID parameter value. -/
def parseCidOpt : Option Bytes → Except CodecError (Option Bytes)
  | none => .ok none
  | some cid =>
      if cid.length ≤ 20 then .ok (some cid) else .error .invalidCidLength

/-- Decode an optional varint parameter value. -/
def parseVarintOpt : Option Bytes → Except CodecError (Option Varint)
  | none => .ok none
  | some bs =>
      match decodeVarintExact bs with
      | .error e => .error e
      | .ok v => .ok (some v)

/-- Decode an optional stateless reset token value. -/
def parseTokenOpt : Option Bytes → Except CodecError (Option Bytes)
  | none => .ok none
  | some tok =>
      if tok.length = 16 then .ok (some tok) else .error .invalidLength

/-- Decode the zero-length `disable_active_migration` marker. -/
def parseDisableMigration : Option Bytes → Except CodecError Bool
  | none => .ok false
  | some bs =>
      if bs.length = 0 then .ok true else .error .invalidLength

/-- Decode a preferred address value: IPv4 address and port, IPv6 address and port, one-byte
connection-ID length, connection ID, and the trailing 16-byte stateless reset token. Fewer than
16 bytes after the connection ID or any extra trailing bytes are refused as `.invalidLength`. -/
def decodePreferredAddressBytes (val : Bytes) : Except CodecError PreferredAddress :=
  match splitParamExact 4 val with
  | .error _ => .error .invalidLength
  | .ok (ipv4, r1) =>
      match splitParamExact 2 r1 with
      | .error _ => .error .invalidLength
      | .ok (port4, r2) =>
          match splitParamExact 16 r2 with
          | .error _ => .error .invalidLength
          | .ok (ipv6, r3) =>
              match splitParamExact 2 r3 with
              | .error _ => .error .invalidLength
              | .ok (port6, r4) =>
                  match r4 with
                  | [] => .error .invalidLength
                  | cidLenByte :: rest =>
                      let cidLen := cidLenByte.toNat
                      if cidLen = 0 || cidLen > 20 then .error .invalidCidLength
                      else
                        match splitParamExact cidLen rest with
                        | .error _ => .error .invalidLength
                        | .ok (cid, r5) =>
                            match splitParamExact 16 r5 with
                            | .error _ => .error .invalidLength
                            | .ok (tok, r6) =>
                                match r6 with
                                | [] =>
                                    .ok { ipv4 := ipv4
                                          ipv4Port := u16OfBytes port4
                                          ipv6 := ipv6
                                          ipv6Port := u16OfBytes port6
                                          connectionId := cid
                                          statelessResetToken := tok }
                                | _ :: _ => .error .invalidLength

/-- Decode an optional preferred address value. -/
def parsePreferredAddressOpt : Option Bytes → Except CodecError (Option PreferredAddress)
  | none => .ok none
  | some bs =>
      match decodePreferredAddressBytes bs with
      | .error e => .error e
      | .ok pa => .ok (some pa)

/-- Decode a QUIC v1 transport parameter block. Refuses duplicate parameter IDs (including
unknown IDs), malformed value lengths and fixed lengths, invalid connection-ID lengths, and
truncation. Unknown parameters with a valid varint length are skipped. -/
def decodeTransportParameters (bs : Bytes) : Except CodecError TransportParameters :=
  match decodeRawList bs with
  | .error e => .error e
  | .ok entries =>
      match checkRawDistinct [] entries with
      | .error e => .error e
      | .ok () =>
          match parseCidOpt (lookupRaw 0x00 entries) with
          | .error e => .error e
          | .ok orig =>
              match parseVarintOpt (lookupRaw 0x01 entries) with
              | .error e => .error e
              | .ok maxIdle =>
                  match parseTokenOpt (lookupRaw 0x02 entries) with
                  | .error e => .error e
                  | .ok token =>
                      match parseVarintOpt (lookupRaw 0x03 entries) with
                      | .error e => .error e
                      | .ok maxUdp =>
                          match parseVarintOpt (lookupRaw 0x04 entries) with
                          | .error e => .error e
                          | .ok maxData =>
                              match parseVarintOpt (lookupRaw 0x05 entries) with
                              | .error e => .error e
                              | .ok streamBidiLocal =>
                                  match parseVarintOpt (lookupRaw 0x06 entries) with
                                  | .error e => .error e
                                  | .ok streamBidiRemote =>
                                      match parseVarintOpt (lookupRaw 0x07 entries) with
                                      | .error e => .error e
                                      | .ok streamUni =>
                                          match parseVarintOpt (lookupRaw 0x08 entries) with
                                          | .error e => .error e
                                          | .ok streamsBidi =>
                                              match parseVarintOpt (lookupRaw 0x09 entries) with
                                              | .error e => .error e
                                              | .ok streamsUni =>
                                                  match parseVarintOpt (lookupRaw 0x0a entries) with
                                                  | .error e => .error e
                                                  | .ok ackExp =>
                                                      match parseVarintOpt
                                                          (lookupRaw 0x0b entries) with
                                                      | .error e => .error e
                                                      | .ok maxAck =>
                                                          match parseDisableMigration
                                                              (lookupRaw 0x0c entries) with
                                                          | .error e => .error e
                                                          | .ok disableMig =>
                                                              match parsePreferredAddressOpt
                                                                  (lookupRaw 0x0d entries) with
                                                              | .error e => .error e
                                                              | .ok preferred =>
                                                                  match parseVarintOpt
                                                                      (lookupRaw 0x0e entries)
                                                                    with
                                                                  | .error e => .error e
                                                                  | .ok activeCidLimit =>
                                                                      match parseCidOpt
                                                                          (lookupRaw 0x0f
                                                                            entries) with
                                                                      | .error e => .error e
                                                                      | .ok initSrc =>
                                                                          match parseCidOpt
                                                                              (lookupRaw
                                                                                0x10 entries) with
                                                                          | .error e => .error e
                                                                          | .ok retrySrc =>
                                                                              .ok {
                                                                                originalDestinationConnectionId := orig
                                                                                maxIdleTimeout := maxIdle
                                                                                statelessResetToken := token
                                                                                maxUdpPayloadSize := maxUdp
                                                                                initialMaxData := maxData
                                                                                initialMaxStreamDataBidiLocal :=
                                                                                  streamBidiLocal
                                                                                initialMaxStreamDataBidiRemote :=
                                                                                  streamBidiRemote
                                                                                initialMaxStreamDataUni :=
                                                                                  streamUni
                                                                                initialMaxStreamsBidi :=
                                                                                  streamsBidi
                                                                                initialMaxStreamsUni :=
                                                                                  streamsUni
                                                                                ackDelayExponent := ackExp
                                                                                maxAckDelay := maxAck
                                                                                disableActiveMigration :=
                                                                                  disableMig
                                                                                preferredAddress :=
                                                                                  preferred
                                                                                activeConnectionIdLimit :=
                                                                                  activeCidLimit
                                                                                initialSourceConnectionId :=
                                                                                  initSrc
                                                                                retrySourceConnectionId :=
                                                                                  retrySrc }

end Quic
