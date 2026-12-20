import Quic.Connection.Engine.Level
import Quic.Connection.Engine.Recovery
import Quic.Connection.Engine.Close
import Quic.PacketNumber

/-!
# Packet assembly and datagram parsing

`assemblePacket` encodes frames, selects the packet-number width, seals the payload with the
send state's keys through `sealWithSendState`, and applies header protection through
`applyHeaderProtection`, producing a protected Initial or Handshake long-header packet or a
protected 1-RTT short-header packet, padded only to the header-protection sample minimum.
`assemblePacketWithToken` adds the outgoing Initial token to Initial long headers while keeping
Handshake headers token-empty; `assemblePacket` is its token-empty wrapper.
`State.assembleDatagram` additionally expands a datagram carrying an Initial packet to the
RFC 9000 §14.1 minimum datagram size of 1200 bytes by appending PADDING frames to the Initial
packet's plaintext, classifies a packet as in flight from its final transmitted plaintext
(caller frames plus synthetic Initial and header-protection sample-minimum PADDING, with the
packet ack-eliciting when a caller frame is), records an in-flight sent packet in the space's
recovery state, and admits an in-flight packet only when the congestion window holds its exact
wire size (`bytesInFlight + datagram.length ≤ cwnd`); non-in-flight packets are exempt. Before
peer address validation, a server datagram that would exceed the anti-amplification bound
`bytesSent + datagram.length ≤ 3 * bytesReceived` is refused without consuming packet number,
key, recovery, or sent-frame state. A successful ack-eliciting send records explicit-time
activity for the idle timer.

`decodeDatagram` splits a coalesced datagram into packets, removes header protection with the
receive keys of the packet's level, reconstructs the full packet number from the space's
largest received packet number, opens the AEAD payload, and decodes the frame sequence. Every
wire, key, and protection refusal is returned as a typed `ConnectionError`.
-/

namespace Quic
namespace Connection
namespace Engine

/-- Encode a frame list as concatenated wire bytes. -/
def encodeFrames : List Frame → Except ConnectionError Bytes
  | [] => .ok []
  | frame :: rest =>
      match encodeFrame frame with
      | .error e => .error (.codec e)
      | .ok head =>
          match encodeFrames rest with
          | .error e => .error e
          | .ok tail => .ok (head ++ tail)

/-- Decode a sequence of frames with fuel equal to the remaining byte count. -/
def decodeFramesAux : Nat → Bytes → Except ConnectionError (List Frame)
  | 0, bs =>
      if bs = [] then .ok [] else .error (.codec .truncated)
  | fuel + 1, bs =>
      if bs = [] then .ok []
      else
        match decodeFrame bs with
        | .error e => .error (.codec e)
        | .ok (frame, rest) =>
            match decodeFramesAux fuel rest with
            | .error e => .error e
            | .ok frames => .ok (frame :: frames)

/-- Decode every frame in a plaintext packet payload. -/
def decodeFrames (bs : Bytes) : Except ConnectionError (List Frame) :=
  decodeFramesAux (bs.length + 1) bs

/-- Seal `plaintext` with the send state under `aad` and apply header protection to the resulting
packet. `ciphertextLen` is the length predicted for header assembly; a primitive returning another
length is refused with `.invalidOutputLength`. -/
private def sealProtected
    (prim : CryptoPrimitives)
    (sendState : PacketSendState)
    (fullPn pnLength ciphertextLen : Nat)
    (aad plaintext : Bytes) :
    Except ConnectionError (Bytes × PacketSendState) :=
  match sealWithSendState prim sendState fullPn aad plaintext with
  | .error e => .error (.protection e)
  | .ok (ciphertext, sendState') =>
      if ciphertext.length ≠ ciphertextLen then
        .error (.protection (.crypto .invalidOutputLength))
      else
        let pnOffset := aad.length - pnLength
        let packet := aad ++ ciphertext
        match applyHeaderProtection prim sendState.keys pnOffset packet with
        | .error e => .error (.protection e)
        | .ok maskedPacket => .ok (maskedPacket, sendState')

/-- Number of trailing PADDING frames needed to extend a plaintext of length `plaintextLen` to
the header-protection sample minimum (`20 - pnLength - tagLength` bytes of plaintext). -/
private def samplePaddingCount
    (fullPn : Nat) (largestAcked : Option Nat) (tagLength plaintextLen : Nat) : Nat :=
  let pnLength := packetNumberLength fullPn largestAcked
  let minPlaintext := 20 - pnLength - tagLength
  if plaintextLen < minPlaintext then
    minPlaintext - plaintextLen
  else 0

/-- Assemble and protect one packet for `space`, placing `token` in an Initial long header and
leaving Handshake long headers token-empty.

The packet number width is selected from `fullPn` and `largestAcked`; Initial and Handshake
packets use long headers and Application packets use short headers with the send state's key
phase. A payload shorter than the header-protection sample window is padded with PADDING frames.
This single-packet helper applies no datagram-size floor; callers that need one expand the
frames before calling it. The protected packet bytes and the send state with its
encrypted-packet count advanced are returned. -/
def assemblePacketWithToken
    (prim : CryptoPrimitives)
    (localScid activeDcid : Bytes)
    (space : PacketNumberSpace)
    (sendState : PacketSendState)
    (fullPn : Nat)
    (largestAcked : Option Nat)
    (token : Bytes)
    (frames : List Frame) :
    Except ConnectionError (Bytes × PacketSendState) :=
  match encodeFrames frames with
  | .error e => .error e
  | .ok encodedPlaintext =>
      let pnLength := packetNumberLength fullPn largestAcked
      let truncated := encodePacketNumber fullPn pnLength
      let tagLength := sendState.keys.algorithm.tagLength
      let padCount :=
        samplePaddingCount fullPn largestAcked tagLength encodedPlaintext.length
      let plaintext := encodedPlaintext ++ List.replicate padCount (0 : UInt8)
      let ciphertextLen := plaintext.length + tagLength
      match space with
      | .application =>
          let header : ShortHeader :=
            { dcid := activeDcid
              spin := false
              keyPhase := sendState.phase
              pnLength := pnLength
              packetNumber := truncated }
          match encodeShortHeader header [] with
          | .error e => .error (.codec e)
          | .ok aad =>
              sealProtected prim sendState fullPn pnLength ciphertextLen aad plaintext
      | .initial | .handshake =>
          let headerType : LongHeaderType :=
            match space with
            | .initial => .initial
            | _ => .handshake
          let headerToken : Bytes :=
            match space with
            | .initial => token
            | _ => []
          let header : LongHeader :=
            { headerType := headerType
              version := 1
              dcid := activeDcid
              scid := localScid
              token := headerToken
              integrityTag := []
              pnLength := pnLength
              packetNumber := truncated
              payloadLength := pnLength + ciphertextLen }
          match encodeLongHeader header (List.replicate ciphertextLen (0 : UInt8)) with
          | .error e => .error (.codec e)
          | .ok encoded =>
              let aad := encoded.take (encoded.length - ciphertextLen)
              sealProtected prim sendState fullPn pnLength ciphertextLen aad plaintext

/-- Assemble and protect one packet with an empty token on long headers. -/
def assemblePacket
    (prim : CryptoPrimitives)
    (localScid activeDcid : Bytes)
    (space : PacketNumberSpace)
    (sendState : PacketSendState)
    (fullPn : Nat)
    (largestAcked : Option Nat)
    (frames : List Frame) :
    Except ConnectionError (Bytes × PacketSendState) :=
  assemblePacketWithToken prim localScid activeDcid space sendState fullPn largestAcked
    [] frames

/-- Header fields needed to locate the protected packet number and packet boundary before
header protection is removed. -/
structure ProtectedLongHeader where
  headerType : LongHeaderType
  dcid : Bytes
  scid : Bytes
  pnOffset : Nat
  packetEnd : Nat
  remaining : Bytes
  deriving Repr, DecidableEq, BEq

/-- Parse the unmasked outer framing of a protected Initial or Handshake long header: version,
connection IDs, Initial token, Length field, packet-number offset, packet end, and the remaining
coalesced datagram bytes. The masked low nibble of the first byte is not inspected. -/
def parseProtectedLong (bs : Bytes) : Except CodecError ProtectedLongHeader :=
  match bs with
  | [] => .error .truncated
  | b0 :: _ =>
      if (b0.toNat / 128) % 2 != 1 then
        .error .invalidHeader
      else if (b0.toNat / 64) % 2 != 1 then
        .error .invalidFixedBit
      else
        let typeBits := (b0.toNat / 16) % 4
        match bs.drop 1 with
        | v0 :: v1 :: v2 :: v3 :: afterVer =>
            let version := v0.toNat * 16777216 + v1.toNat * 65536
              + v2.toNat * 256 + v3.toNat
            if version != 1 then
              .error .unsupportedVersion
            else
              let headerType : LongHeaderType :=
                match typeBits with
                | 2 => .handshake
                | _ => .initial
              match afterVer with
              | [] => .error .truncated
              | dlenByte :: restD =>
                  let dcidLen := dlenByte.toNat
                  if dcidLen > 20 then
                    .error .invalidCidLength
                  else
                    match splitBytesAt dcidLen restD with
                    | none => .error .truncated
                    | some (dcid, restD2) =>
                        match restD2 with
                        | [] => .error .truncated
                        | slenByte :: restS =>
                            let scidLen := slenByte.toNat
                            if scidLen > 20 then
                              .error .invalidCidLength
                            else
                              match splitBytesAt scidLen restS with
                              | none => .error .truncated
                              | some (scid, restS2) =>
                                  let tokenResult : Except CodecError Bytes :=
                                    if headerType == .initial then
                                      match Varint.decode restS2 with
                                      | .error e => .error e
                                      | .ok (tv, afterLen) =>
                                          match splitBytesAt tv.value afterLen with
                                          | none => .error .truncated
                                          | some (_, afterTok) => .ok afterTok
                                    else .ok restS2
                                  match tokenResult with
                                  | .error e => .error e
                                  | .ok afterToken =>
                                      match Varint.decode afterToken with
                                      | .error e => .error e
                                      | .ok (lenVar, afterLength) =>
                                          let payloadLength := lenVar.value
                                          if payloadLength < 1 then
                                            .error .invalidLength
                                          else
                                            let pnOffset := bs.length - afterLength.length
                                            match splitBytesAt payloadLength afterLength with
                                            | none => .error .truncated
                                            | some (_, remaining) =>
                                                .ok
                                                  { headerType := headerType
                                                    dcid := dcid
                                                    scid := scid
                                                    pnOffset := pnOffset
                                                    packetEnd := pnOffset + payloadLength
                                                    remaining := remaining }
        | _ => .error .truncated

/-- A decoded packet: its space, reconstructed full packet number, decoded frames, header
identities for Initial peer-CID tracking, and the Retry header and tag-less wire bytes when the
packet is a Retry. -/
structure DecodedPacket where
  space : PacketNumberSpace
  packetNumber : Nat
  frames : List Frame
  headerType : Option LongHeaderType := none
  dcid : Bytes := []
  scid : Bytes := []
  /-- Decoded Retry long header, present only for a Retry packet. -/
  retryHeader : Option LongHeader := none
  /-- Retry packet wire bytes without the trailing 16-byte integrity tag. -/
  retryPacketNoTag : Option Bytes := none
  deriving Repr, DecidableEq, BEq

/-- Decode one protected long-header packet and the remaining coalesced datagram bytes. -/
def decodeLongPacket
    (prim : CryptoPrimitives) (state : State S) (bs : Bytes) :
    Except ConnectionError (DecodedPacket × Bytes) :=
  match bs with
  | [] => .error (.codec .truncated)
  | b0 :: _ =>
      let typeBits := (b0.toNat / 16) % 4
      if typeBits == 1 then
        .error .unsupportedFeature
      else if typeBits == 3 then
        match decodeLongHeader bs with
        | .error e => .error (.codec e)
        | .ok (h, _, rest) =>
            let retryPacketNoTag := bs.take (bs.length - 16)
            .ok
              ({ space := .application
                 packetNumber := 0
                 frames := []
                 headerType := some .retry
                 dcid := h.dcid
                 scid := h.scid
                 retryHeader := some h
                 retryPacketNoTag := some retryPacketNoTag }, rest)
      else
        match parseProtectedLong bs with
        | .error e => .error (.codec e)
        | .ok info =>
            let space : PacketNumberSpace :=
              match info.headerType with
              | .initial => .initial
              | .handshake => .handshake
              | _ => .initial
            let level : EncryptionLevel :=
              match space with
              | .initial => .initial
              | .handshake => .handshake
              | .application => .oneRtt
            let lk := state.keys.get level
            if lk.discarded then
              .error .keysUnavailable
            else
              match lk.receive with
              | none => .error .keysUnavailable
              | some recvKeys =>
                  let packetBytes := bs.take info.packetEnd
                  match removeHeaderProtection prim recvKeys info.pnOffset packetBytes with
                  | .error e => .error (.protection e)
                  | .ok unmasked =>
                      match decodeLongHeader unmasked with
                      | .error e => .error (.codec e)
                      | .ok (h, body, _rest) =>
                          let largest :=
                            match (state.packetSpace space).ack.largestReceived with
                            | none => 0
                            | some l => l
                          let fullPn := decodePacketNumber largest h.packetNumber h.pnLength
                          let aad := unmasked.take (unmasked.length - body.length)
                          match openPayload prim recvKeys fullPn aad body with
                          | .error e => .error (.protection (.crypto e))
                          | .ok plaintext =>
                              match decodeFrames plaintext with
                              | .error e => .error e
                              | .ok frames =>
                                  .ok
                                    ({ space := space
                                       packetNumber := fullPn
                                       frames := frames
                                       headerType := some h.headerType
                                       dcid := h.dcid
                                       scid := h.scid }, info.remaining)

/-- Whether `cid` is a prefix of `bs`. -/
def cidMatchesPrefix (cid bs : Bytes) : Bool :=
  if cid.length ≤ bs.length then
    bs.take cid.length == cid
  else
    false

/-- Find the active local connection ID matching the short header's destination connection ID. -/
def findLocalCidEntry (ids : ConnectionIds) (rest : Bytes) : Option ConnectionIdEntry :=
  (ConnectionIds.activeEntries ids).find? (fun e => cidMatchesPrefix e.connectionId rest)

/-- Decode one protected short-header packet. A short header consumes the remainder of the
datagram. -/
def decodeShortPacket
    (prim : CryptoPrimitives) (state : State S) (bs : Bytes) :
    Except ConnectionError (DecodedPacket × Bytes) :=
  match bs with
  | [] => .error (.codec .truncated)
  | _ :: rest =>
      match findLocalCidEntry state.localConnectionIds rest with
      | none => .error (.connectionId .unknownSequence)
      | some entry =>
          let dcidLen := entry.connectionId.length
          let pnOffset := 1 + dcidLen
          let lk := state.keys.oneRtt
          if lk.discarded then
            .error .keysUnavailable
          else
            match lk.receive with
            | none => .error .keysUnavailable
            | some recvKeys =>
                match removeHeaderProtection prim recvKeys pnOffset bs with
                | .error e => .error (.protection e)
                | .ok unmasked =>
                    match decodeShortHeader dcidLen unmasked with
                    | .error e => .error (.codec e)
                    | .ok (h, payload) =>
                        let largest :=
                          match (state.packetSpace .application).ack.largestReceived with
                          | none => 0
                          | some l => l
                        let fullPn := decodePacketNumber largest h.packetNumber h.pnLength
                        let headerLen := 1 + dcidLen + h.pnLength
                        let aad := unmasked.take headerLen
                        match openPayload prim recvKeys fullPn aad payload with
                        | .error e => .error (.protection (.crypto e))
                        | .ok plaintext =>
                            match decodeFrames plaintext with
                            | .error e => .error e
                            | .ok frames =>
                                .ok
                                  ({ space := .application
                                     packetNumber := fullPn
                                     frames := frames
                                     headerType := none
                                     dcid := h.dcid
                                     scid := [] }, [])

/-- Decode a coalesced datagram into packets with fuel on the remaining byte length. -/
def decodeDatagramAux (fuel : Nat) (prim : CryptoPrimitives) (state : State S) (bs : Bytes) :
    Except ConnectionError (List DecodedPacket) :=
  match fuel with
  | 0 => if bs = [] then .ok [] else .error (.codec .truncated)
  | fuel + 1 =>
      match bs with
      | [] => .ok []
      | b0 :: _ =>
          if (b0.toNat / 128) % 2 == 1 then
            match decodeLongPacket prim state bs with
            | .error e => .error e
            | .ok (pkt, rest) =>
                match decodeDatagramAux fuel prim state rest with
                | .error e => .error e
                | .ok pkts => .ok (pkt :: pkts)
          else
            match decodeShortPacket prim state bs with
            | .error e => .error e
            | .ok (pkt, rest) =>
                if rest = [] then .ok [pkt] else .error (.codec .invalidLength)

/-- Decode all protected packets in a datagram. -/
def decodeDatagram (prim : CryptoPrimitives) (state : State S) (bs : Bytes) :
    Except ConnectionError (List DecodedPacket) :=
  decodeDatagramAux (bs.length + 1) prim state bs

/-- Decode the first protected packet of a datagram and return the remaining coalesced bytes.
Long-header packets consume their declared length; a short-header packet consumes the rest of
the datagram. -/
def decodeFirstPacket (prim : CryptoPrimitives) (state : State S) (bs : Bytes) :
    Except ConnectionError (DecodedPacket × Bytes) :=
  match bs with
  | [] => .error (.codec .truncated)
  | b0 :: _ =>
      if (b0.toNat / 128) % 2 == 1 then
        decodeLongPacket prim state bs
      else
        decodeShortPacket prim state bs

/-- Canonical QUIC varint wire width for a value below `2 ^ 62`. -/
private def varintWireWidth (n : Nat) : Nat :=
  if n < 2 ^ 6 then 1
  else if n < 2 ^ 14 then 2
  else if n < 2 ^ 30 then 4
  else 8

/-- Plaintext length that makes a single protected Initial packet exactly `target` bytes long.

The protected datagram length is the fixed long-header prefix plus the `Length` varint width
plus the plaintext length plus the authentication tag. The `Length` varint encodes
`pnLength + plaintextLength + tagLength`, so the width is checked against the plaintext length
it selects. When no width yields a length at least `encodedLen`, `encodedLen` is returned
unchanged. -/
private def initialTargetPlaintextLength
    (dcidLen scidLen tokenLen pnLength tagLength target encodedLen : Nat) : Nat :=
  let headerPrefixLen :=
    1 + 4 + 1 + dcidLen + 1 + scidLen
      + varintWireWidth tokenLen + tokenLen + pnLength + tagLength
  let budget := target - headerPrefixLen
  let forWidth (w : Nat) : Option Nat :=
    if w ≤ budget then
      let plaintextLen := budget - w
      if varintWireWidth (pnLength + plaintextLen + tagLength) == w
          && plaintextLen ≥ encodedLen then
        some plaintextLen
      else none
    else none
  match forWidth 1 with
  | some n => n
  | none =>
      match forWidth 2 with
      | some n => n
      | none =>
          match forWidth 4 with
          | some n => n
          | none =>
              match forWidth 8 with
              | some n => n
              | none => encodedLen

namespace State

/-- Assemble one protected datagram in `space` from `frames`, allocating the space's next packet
number, advancing the send key state, recording the sent frames for retransmission, and adding
the datagram's bytes to `bytesSent`.

In-flight classification uses the final transmitted plaintext: the caller's frames, synthetic
trailing PADDING frames expanding an Initial datagram to the RFC 9000 §14.1 minimum datagram
size of 1200 bytes, and the header-protection sample-minimum PADDING frames applied by
`assemblePacket`. A packet is in flight when a caller frame is ack-eliciting or the final
plaintext contains at least one PADDING frame. An admitted in-flight packet is recorded in the
space's `RecoveryState` at the state's `currentTime` with the datagram's exact wire length and
its ack-eliciting flag; a non-in-flight packet leaves recovery unchanged.

For `space = .initial`, the datagram is padded with trailing PADDING frames inside the Initial
packet plaintext to the 1200-byte minimum whenever the unpadded datagram is shorter; the
protected datagram is therefore always at least 1200 bytes, and exactly 1200 when the caller's
frames plus header fit below that. The synthetic padding is not added to `sentFrames`. A
packet's caller frames are recorded in `sentFrames` only when at least one frame is
retransmittable, so ACK-only and PADDING-only packets are not retained for loss retransmission.
Handshake and Application datagrams receive only the sample-minimum padding applied by
`assemblePacket`.

An in-flight send is admitted only when `bytesInFlight + datagram.length ≤ cwnd` at the exact
wire length; a non-in-flight packet is exempt from congestion admission. Before peer address
validation, a datagram is admitted only when `bytesSent + datagram.length ≤ 3 * bytesReceived`.
A blocked in-flight send or anti-amplification refusal returns `ConnectionError.invalidState`
without consuming a packet number, send-key state, generated bytes, recovery state, or
sent-frame record. Refusals take precedence in order: closed connection, discarded space or
send key, frame encoding, packet assembly or protection, congestion admission, then
anti-amplification admission. A successful ack-eliciting send updates `lastActivity` to the
state's `currentTime` and restarts the idle deadline. -/
def assembleDatagram (prim : CryptoPrimitives) (st : State S)
    (space : PacketNumberSpace) (frames : List Frame) :
    Except ConnectionError (State S × Bytes) :=
  if st.status = .closed then
    .error .connectionClosed
  else
    let sp := st.packetSpace space
    if sp.discarded then
      .error .keysUnavailable
    else
      let level := space.sendLevel
      let lk := st.keys.get level
      if lk.discarded then
        .error .keysUnavailable
      else
        match lk.send with
        | none => .error .keysUnavailable
        | some sendState =>
            let fullPn := sp.nextPacketNumber
            match encodeFrames frames with
            | .error e => .error e
            | .ok encoded =>
                let initialPadCount :=
                  match space with
                  | .initial =>
                      let pnLength := packetNumberLength fullPn sp.recovery.largestAcked
                      let tagLength := sendState.keys.algorithm.tagLength
                      let targetPlaintext :=
                        initialTargetPlaintextLength st.activeDcid.length
                          st.config.localInitialScid.length st.initialToken.length
                          pnLength tagLength 1200 encoded.length
                      targetPlaintext - encoded.length
                  | _ => 0
                let sendFrames :=
                  if initialPadCount > 0 then
                    frames ++ List.replicate initialPadCount .padding
                  else frames
                match encodeFrames sendFrames with
                | .error e => .error e
                | .ok encodedSend =>
                    match assemblePacketWithToken prim st.config.localInitialScid st.activeDcid
                        space sendState fullPn sp.recovery.largestAcked st.initialToken
                        sendFrames with
                    | .error e => .error e
                    | .ok (datagram, sendState') =>
                        let ackEliciting := frames.any frameIsAckEliciting
                        let callerPadding := frames.any (fun f => f == .padding)
                        let syntheticPadding := initialPadCount > 0
                        let samplePadding :=
                          samplePaddingCount fullPn sp.recovery.largestAcked
                            sendState.keys.algorithm.tagLength encodedSend.length > 0
                        let inFlight :=
                          ackEliciting || callerPadding || syntheticPadding || samplePadding
                        if inFlight &&
                            decide (sp.recovery.congestion.cwnd <
                              sp.recovery.congestion.bytesInFlight + datagram.length) then
                          .error .invalidState
                        else if !antiAmplificationAllows st datagram.length then
                          .error .invalidState
                        else
                          let retransmittable := frames.any frameIsRetransmittable
                          let sp' :=
                            { sp with
                              nextPacketNumber := fullPn + 1
                              sentFrames :=
                                if !retransmittable then sp.sentFrames
                                else
                                  sp.sentFrames ++
                                    [{ packetNumber := fullPn, frames := frames }]
                              recovery :=
                                if inFlight then
                                  RecoveryState.onPacketSent sp.recovery fullPn st.currentTime
                                    datagram.length ackEliciting
                                else sp.recovery }
                          let stRaw :=
                            { (st.withPacketSpace space sp') with
                              keys := st.keys.setAt level { lk with send := some sendState' }
                              bytesSent := st.bytesSent + datagram.length }
                          let st' :=
                            if ackEliciting then
                              State.touchActivity stRaw st.currentTime
                            else stRaw
                          .ok (st', datagram)

end State

/-- Why a datagram assembly was refused by the congestion or anti-amplification limits. -/
inductive AssembleBlock where
  | congestion
  | antiAmplification
  deriving Repr, DecidableEq, BEq

namespace State

/-- Assemble a datagram, distinguishing an anti-amplification refusal from a congestion
refusal. A refusal carries no state change; the congestion probe uses a copy with peer address
validation granted so that only a congestion refusal can remain. -/
def assembleDatagramBlocked (prim : CryptoPrimitives) (st : State S)
    (space : PacketNumberSpace) (frames : List Frame) :
    Except ConnectionError (Except AssembleBlock (State S × Bytes)) :=
  match State.assembleDatagram prim st space frames with
  | .ok result => .ok (.ok result)
  | .error .invalidState =>
      match State.assembleDatagram prim { st with peerAddressValidated := true } space frames with
      | .ok _ => .ok (.error .antiAmplification)
      | .error .invalidState => .ok (.error .congestion)
      | .error e => .error e
  | .error e => .error e

end State

end Engine
end Connection
end Quic
