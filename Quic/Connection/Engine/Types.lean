import Quic.Error
import Quic.Packet
import Quic.Frame
import Quic.TransportParams
import Quic.Keys
import Quic.Protection
import Quic.Ack
import Quic.Recovery
import Quic.Handshake
import Quic.Tls
import Quic.Connection.Ids
import Quic.Connection.Params
import Quic.Stream.Id
import Quic.Stream.Send
import Quic.Stream.Receive
import Quic.Stream.Flow
import Quic.Stream.Data

/-!
# Connection-engine public types and invariants

This module fixes the pure connection engine's public configuration, status, packet-number
space, key-table, stream-table, connection state, event, action, and observation surface.
Everything is an immutable value over explicit `Quic.Time`, caller-supplied connection IDs and
cryptographic primitives, and the delivered wire and protocol-core modules. No function reads a
clock, opens a socket, or imports an IO or carrier capability.
-/

namespace Quic
namespace Connection
namespace Engine

/-- Engine configuration supplied to `create`. `initialDcid` is the destination connection ID
used for the first Initial flight and Initial key derivation, `originalDcid` is the original
destination connection ID recorded for transport-parameter validation, and `retrySourceCid` is
present only when a Retry occurred. -/
structure Config where
  role : Endpoint
  localTransportParameters : TransportParameters
  initialDcid : Bytes
  localInitialScid : Bytes
  originalDcid : Bytes
  retrySourceCid : Option Bytes := none
  offeredCipherSuites : List CipherSuite := allowedCipherSuites
  alpnProtocols : List Bytes := []
  maxDatagramSize : Nat := 1200
  localResetToken : Option Bytes := none
  deriving Repr, DecidableEq, BEq

/-- Lifecycle status of a connection endpoint. -/
inductive Status where
  | handshaking
  | established
  | closing
  | closed
  deriving Repr, DecidableEq, BEq

/-- Origin of a connection close. -/
inductive CloseSource where
  | local
  | peer
  | idleTimeout
  | transportError
  deriving Repr, DecidableEq, BEq

/-- Recorded reason for a connection close. -/
structure CloseInfo where
  errorCode : Nat
  frameType : Option Nat := none
  reason : Bytes := []
  source : CloseSource
  deriving Repr, DecidableEq, BEq

/-- Packet-number spaces (RFC 9000 §12.3). 0-RTT and 1-RTT packets share the application-data
packet-number space. -/
inductive PacketNumberSpace where
  | initial
  | handshake
  | application
  deriving Repr, DecidableEq, BEq

/-- Map an encryption level to the packet-number space whose numbering it uses; `zeroRtt` and
`oneRtt` both map to `.application`. -/
def PacketNumberSpace.ofEncryptionLevel : EncryptionLevel → PacketNumberSpace
  | .initial => .initial
  | .zeroRtt => .application
  | .handshake => .handshake
  | .oneRtt => .application

/-- The encryption level that carries a packet-number space's send keys; the application space
uses 1-RTT keys because 0-RTT is unsupported. -/
def PacketNumberSpace.sendLevel : PacketNumberSpace → EncryptionLevel
  | .initial => .initial
  | .handshake => .handshake
  | .application => .oneRtt

/-- Frames sent in one packet, retained for loss retransmission. -/
structure SentPacketFrames where
  packetNumber : Nat
  frames : List Frame
  deriving Repr, DecidableEq, BEq

/-- Upper bound on CRYPTO stream receive offsets; CRYPTO streams are not flow-controlled. -/
def cryptoStreamReceiveLimit : Nat := 2 ^ 62

/-- State of one packet-number space: the next packet number to allocate, received-packet ACK
ranges, recovery state, CRYPTO receive reassembly and send offset, frames sent per packet for
retransmission, queued retransmission frames, and whether the space has been discarded. -/
structure PacketSpace where
  space : PacketNumberSpace
  nextPacketNumber : Nat := 0
  ack : AckRanges
  recovery : RecoveryState
  cryptoRecv : RecvData
  cryptoSendOffset : Nat := 0
  sentFrames : List SentPacketFrames := []
  retransmitFrames : List Frame := []
  discarded : Bool := false
  deriving Repr, DecidableEq, BEq

/-- Well-formed packet-number space: recovery and ACK state satisfy their own invariants, CRYPTO
receive reassembly satisfies its invariant, every in-flight and sent-frame packet number is below
`nextPacketNumber`, and sent-frame packet numbers are distinct. -/
def PacketSpace.WellFormed (s : PacketSpace) : Prop :=
  s.recovery.WellFormed
    ∧ s.ack.WellFormed
    ∧ s.cryptoRecv.Invariant
    ∧ (∀ p ∈ s.recovery.sent, p.packetNumber < s.nextPacketNumber)
    ∧ (∀ r ∈ s.sentFrames, r.packetNumber < s.nextPacketNumber)
    ∧ (s.sentFrames.map (fun r => r.packetNumber)).Nodup

/-- Boolean pairwise check matching `List.Pairwise` for segment offsets. -/
def segmentPairwiseLe : List Segment → Bool
  | [] => true
  | a :: rest =>
      rest.all (fun b => decide (a.offset ≤ b.offset)) && segmentPairwiseLe rest

theorem segmentPairwiseLe_iff (l : List Segment) :
    segmentPairwiseLe l = true ↔ l.Pairwise (fun a b => a.offset ≤ b.offset) := by
  induction l with
  | nil => simp [segmentPairwiseLe]
  | cons a rest ih =>
      simp only [segmentPairwiseLe, Bool.and_eq_true, List.all_eq_true, List.pairwise_cons]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun b hb => of_decide_eq_true (h1 b hb), ih.mp h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun b hb => decide_eq_true (h1 b hb), ih.mpr h2⟩

/-- Boolean check matching `RecvData.Invariant`. -/
def recvDataOk (d : RecvData) : Bool :=
  decide (d.stream.highestOffset ≤ d.stream.maxData) &&
  (match d.stream.finalSize with
    | none => true
    | some f => decide (d.stream.highestOffset ≤ f)) &&
  decide (d.contiguous ≤ d.stream.highestOffset) &&
  d.segments.all (fun seg => decide (seg.endOffset ≤ d.stream.highestOffset)) &&
  segmentPairwiseLe d.segments

theorem recvDataOk_iff (d : RecvData) : recvDataOk d = true ↔ d.Invariant := by
  unfold recvDataOk RecvData.Invariant
  cases d.stream.finalSize with
  | none => simp [segmentPairwiseLe_iff, List.all_eq_true, and_assoc]
  | some f => simp [segmentPairwiseLe_iff, List.all_eq_true, and_assoc]

instance (d : RecvData) : Decidable d.Invariant :=
  decidable_of_iff (recvDataOk d = true) (recvDataOk_iff d)

instance (s : PacketSpace) : Decidable s.WellFormed := by
  unfold PacketSpace.WellFormed
  infer_instance

/-- Packet-protection keys and key phase for one encryption level. -/
structure LevelKeys where
  send : Option PacketSendState := none
  receive : Option PacketKeys := none
  receiveKeyPhase : Bool := false
  discarded : Bool := false
  deriving Repr, DecidableEq, BEq

namespace LevelKeys

/-- Level with no keys installed. -/
def empty : LevelKeys := {}

end LevelKeys

/-- Per-encryption-level key table. The Initial level is derived from the client's first
Destination Connection ID; 0-RTT keys are never installed; Handshake and 1-RTT keys are installed
from TLS traffic secrets. -/
structure KeyTable where
  initial : LevelKeys := {}
  zeroRtt : LevelKeys := {}
  handshake : LevelKeys := {}
  oneRtt : LevelKeys := {}
  deriving Repr, DecidableEq, BEq

namespace KeyTable

/-- The key entry for an encryption level. -/
def get (kt : KeyTable) (level : EncryptionLevel) : LevelKeys :=
  match level with
  | .initial => kt.initial
  | .zeroRtt => kt.zeroRtt
  | .handshake => kt.handshake
  | .oneRtt => kt.oneRtt

/-- The key entry used to send in a packet-number space. -/
def forSpace (kt : KeyTable) (space : PacketNumberSpace) : LevelKeys :=
  kt.get space.sendLevel

/-- Replace the key entry for an encryption level. -/
def setAt (kt : KeyTable) (level : EncryptionLevel) (entry : LevelKeys) : KeyTable :=
  match level with
  | .initial => { kt with initial := entry }
  | .zeroRtt => { kt with zeroRtt := entry }
  | .handshake => { kt with handshake := entry }
  | .oneRtt => { kt with oneRtt := entry }

/-- Replace the key entry used to send in a packet-number space. -/
def setForSpace (kt : KeyTable) (space : PacketNumberSpace) (entry : LevelKeys) : KeyTable :=
  kt.setAt space.sendLevel entry

end KeyTable

/-- Whether a stream has reached a FIN on the receive side, its final size if known, and any
recorded reset or stop-sending application error code. -/
structure StreamEntry where
  id : StreamId
  kind : StreamType
  initiator : Endpoint
  send : Option SendStream := none
  recv : RecvData
  readOffset : Nat := 0
  finSeen : Bool := false
  /-- Whether the receive side's FIN was already delivered to the application by `read`. -/
  finDelivered : Bool := false
  finalSize : Option Nat := none
  resetCode : Option Varint := none
  stopSendingCode : Option Varint := none
  accepted : Bool := false
  deriving Repr, DecidableEq, BEq

/-- Stream multiplexing and flow-control table for one endpoint. Local stream-ID spaces carry
peer-granted `MAX_STREAMS` credit; `peerBidiLimit`/`peerUniLimit` bound peer-initiated streams
and `peerBidiOpened`/`peerUniOpened` count them. `sendFlow` accounts sent stream bytes against
peer credit and `recvFlow` accounts received stream bytes against local credit. -/
structure StreamTable where
  role : Endpoint
  localBidi : StreamIdSpace
  localUni : StreamIdSpace
  peerBidiLimit : Nat := 0
  peerUniLimit : Nat := 0
  peerBidiOpened : Nat := 0
  peerUniOpened : Nat := 0
  localBidiLocalLimit : Nat := 0
  localBidiRemoteLimit : Nat := 0
  localUniLimit : Nat := 0
  /-- Peer-granted per-stream send limits applied from the peer's transport parameters:
  `initial_max_stream_data_bidi_local` for peer-initiated bidirectional streams,
  `initial_max_stream_data_bidi_remote` for locally initiated bidirectional streams, and
  `initial_max_stream_data_uni` for locally initiated unidirectional streams. -/
  peerBidiLocalDataLimit : Nat := 0
  peerBidiRemoteDataLimit : Nat := 0
  peerUniDataLimit : Nat := 0
  entries : List StreamEntry := []
  acceptQueue : List StreamId := []
  sendFlow : FlowTable
  recvFlow : FlowTable
  deriving Repr, DecidableEq, BEq

namespace StreamTable

/-- Value of an optional transport-parameter varint, or `0` when absent. -/
def tpValue (o : Option Varint) : Nat :=
  match o with
  | none => 0
  | some v => v.value

/-- Empty stream table for an endpoint and its local transport parameters. Local receive limits
come from the local parameters; peer-granted send limits start at zero until the peer's
transport parameters are applied. -/
def empty (role : Endpoint) (localTp : TransportParameters) : StreamTable :=
  { role := role
    localBidi := { endpoint := role, kind := .bidi, nextIndex := 0, maxStreams := 0 }
    localUni := { endpoint := role, kind := .uni, nextIndex := 0, maxStreams := 0 }
    peerBidiLimit := tpValue localTp.initialMaxStreamsBidi
    peerUniLimit := tpValue localTp.initialMaxStreamsUni
    peerBidiOpened := 0
    peerUniOpened := 0
    localBidiLocalLimit := tpValue localTp.initialMaxStreamDataBidiLocal
    localBidiRemoteLimit := tpValue localTp.initialMaxStreamDataBidiRemote
    localUniLimit := tpValue localTp.initialMaxStreamDataUni
    entries := []
    acceptQueue := []
    sendFlow := { maxData := 0, offsets := [] }
    recvFlow := { maxData := tpValue localTp.initialMaxData, offsets := [] } }

/-- Whether stream `sid` has an entry in the table. -/
def hasStream (t : StreamTable) (sid : StreamId) : Bool :=
  t.entries.any (fun e => e.id == sid)

/-- The sending half of stream `sid`, when present. -/
def sendStream (t : StreamTable) (sid : StreamId) : Option SendStream :=
  match t.entries.find? (fun e => e.id == sid) with
  | none => none
  | some e => e.send

/-- The local stream-ID space of the given direction type. -/
def localSpace (t : StreamTable) (kind : StreamType) : StreamIdSpace :=
  match kind with
  | .bidi => t.localBidi
  | .uni => t.localUni

/-- The entry for stream `sid`, when present. -/
def findEntry (t : StreamTable) (sid : StreamId) : Option StreamEntry :=
  t.entries.find? (fun e => e.id == sid)

/-- Well-formed stream table: both flow tables are well-formed and within their connection
limits, entry stream IDs are distinct, every receive buffer satisfies its reassembly invariant,
and every present send stream stays within its stream send limit. -/
def WellFormed (t : StreamTable) : Prop :=
  t.sendFlow.WellFormed
    ∧ t.recvFlow.WellFormed
    ∧ t.sendFlow.total ≤ t.sendFlow.maxData
    ∧ t.recvFlow.total ≤ t.recvFlow.maxData
    ∧ (t.entries.map (fun e => e.id.value)).Nodup
    ∧ (∀ e ∈ t.entries, e.recv.Invariant)
    ∧ (∀ e ∈ t.entries, ∀ s, e.send = some s → s.nextOffset ≤ s.maxData)

instance (t : StreamTable) : Decidable (WellFormed t) := by
  unfold WellFormed
  infer_instance

/-- Assemble the bytes of a contiguous received prefix from offset-sorted segments. -/
def assembleSegmentPrefix : List Segment → Nat → Nat → Bytes
  | [], _, _ => []
  | seg :: rest, pos, limit =>
      if pos ≥ limit then []
      else if seg.offset > pos then []
      else if seg.endOffset ≤ pos then assembleSegmentPrefix rest pos limit
      else
        let takeTo := min seg.endOffset limit
        let count := takeTo - pos
        let startIdx := pos - seg.offset
        (seg.data.drop startIdx).take count
          ++ assembleSegmentPrefix rest takeTo limit

/-- Assemble the contiguous reassembled prefix of a receive buffer. -/
def contiguousBytes (d : RecvData) : Bytes :=
  (assembleSegmentPrefix d.segments 0 d.contiguous).take d.contiguous

/-- Unread contiguous bytes available on stream `sid`, or an empty list when the stream is
absent. -/
def streamDataAvailable (t : StreamTable) (sid : StreamId) : Bytes :=
  match t.findEntry sid with
  | none => []
  | some e => (contiguousBytes e.recv).drop e.readOffset

/-- Accepted peer streams waiting for the application to accept them, in order. -/
def acceptedStreams (t : StreamTable) : List StreamId := t.acceptQueue

end StreamTable

/-- Local connection-ID manager structural invariant matching the connection-ID proof predicate:
unique sequence numbers below `nextSeq`, unique 1..20-byte connection IDs, 16-byte-shaped
stateless-reset tokens, distinct issued tokens across active and retired entries, an active count
within the limit, and `nextSeq` within the 62-bit sequence space. -/
def TokenShapeOk (token : Option Bytes) : Prop :=
  ∀ t, token = some t → t.length = 16

instance (token : Option Bytes) : Decidable (TokenShapeOk token) :=
  match token with
  | none =>
      isTrue (by
        intro t ht
        cases ht)
  | some tok =>
      if h : tok.length = 16 then
        isTrue (by
          intro t ht
          injection ht with hEq
          subst hEq
          exact h)
      else
        isFalse (by
          intro hOK
          exact h (hOK tok rfl))

def connectionIdsStructuralWellFormed (m : ConnectionIds) : Prop :=
  (m.entries.map (fun e => e.sequence)).Nodup
    ∧ (∀ e ∈ m.entries, e.sequence < m.nextSeq)
    ∧ (m.entries.map (fun e => e.connectionId)).Nodup
    ∧ (∀ e ∈ m.entries,
        1 ≤ e.connectionId.length
          ∧ e.connectionId.length ≤ 20
          ∧ TokenShapeOk e.statelessResetToken)
    ∧ (m.entries.filterMap (fun e => e.statelessResetToken)).Nodup
    ∧ ConnectionIds.activeCount m ≤ m.activeLimit
    ∧ m.nextSeq ≤ ConnectionIds.sequenceLimit

instance (m : ConnectionIds) : Decidable (connectionIdsStructuralWellFormed m) := by
  unfold connectionIdsStructuralWellFormed
  infer_instance

/-- Connection-engine events: received datagrams, timer expiries, application stream and
connection-ID requests, and connection close requests. -/
inductive Event where
  | receiveDatagram (bytes : Bytes)
  | timerExpired
  | openStream (kind : StreamType)
  | acceptStream
  | writeStream (sid : StreamId) (data : Bytes) (fin : Bool)
  | finishStream (sid : StreamId)
  | resetStream (sid : StreamId) (code : Varint)
  | stopSending (sid : StreamId) (code : Varint)
  | readStream (sid : StreamId) (maxBytes : Nat)
  | issueConnectionId (cid : Bytes) (token : Option Bytes)
  | retireConnectionId (sequence : Nat)
  | close (code : Nat) (reason : Bytes)
  | closeApplication (code : Nat) (reason : Bytes)
  deriving Repr, DecidableEq, BEq

/-- Connection-engine actions: datagrams and timers for a driver, stream events for the
application, and a connection-close notification. -/
inductive Action where
  | sendDatagram (bytes : Bytes)
  | armTimer (deadline : Time)
  | streamAccepted (sid : StreamId)
  | streamData (sid : StreamId) (data : Bytes) (fin : Bool)
  | streamReset (sid : StreamId) (code : Varint)
  | streamStopped (sid : StreamId) (code : Varint)
  | connectionClosed (info : CloseInfo)
  deriving Repr, DecidableEq, BEq

/-- A datagram withheld because sending it would exceed the server anti-amplification limit
before peer address validation. `cryptoLevel` and `cryptoLength` record a withheld CRYPTO chunk
whose send offset advances only when the datagram is released. -/
structure HeldSend where
  space : PacketNumberSpace
  frames : List Frame
  cryptoLevel : Option EncryptionLevel := none
  cryptoLength : Nat := 0
  deriving Repr, DecidableEq, BEq

/-- Complete pure connection state for a handshake session type `S`. -/
structure State (S : Type) where
  config : Config
  status : Status := .handshaking
  localConnectionIds : ConnectionIds
  peerConnectionIds : List ConnectionIdEntry := []
  activeDcid : Bytes := []
  originalDcid : Bytes := []
  peerInitialScid : Bytes := []
  retrySourceCid : Option Bytes := none
  initialSpace : PacketSpace
  handshakeSpace : PacketSpace
  applicationSpace : PacketSpace
  keys : KeyTable
  session : Option S := none
  peerTransportParameters : Option TransportParameters := none
  selectedAlpn : Option Bytes := none
  handshakeComplete : Bool := false
  handshakeConfirmed : Bool := false
  streams : StreamTable
  /-- Stream events produced while processing received frames, drained into the step's action
  list when the packet finishes. -/
  pendingStreamActions : List Action := []
  bytesReceived : Nat := 0
  bytesSent : Nat := 0
  peerAddressValidated : Bool := true
  lastActivity : Time := 0
  idleDeadline : Option Time := none
  /-- Explicit time of the event currently being processed, used as the send timestamp when
  packets are assembled. Zero at construction. -/
  currentTime : Time := 0
  /-- Datagrams withheld by the anti-amplification limit, in send order. -/
  heldSends : List HeldSend := []
  closeInfo : Option CloseInfo := none
  /-- Drain deadline while the connection is closing, set when a local close starts. -/
  closingDeadline : Option Time := none
  /-- Frame and packet-number space used for this endpoint's local close retransmission. -/
  closeFrame : Option Frame := none
  closePacketSpace : Option PacketNumberSpace := none
  keyUpdate : KeyUpdateState :=
    { confirmed := false, updatesInitiated := 0, currentPhaseAcknowledged := false }
  integrity : Option IntegrityState := none
  initialCryptoFed : Nat := 0
  handshakeCryptoFed : Nat := 0
  applicationCryptoFed : Nat := 0
  /-- Initial token carried in outgoing Initial long headers; empty until a Retry is adopted. -/
  initialToken : Bytes := []
  /-- Initial CRYPTO bytes emitted or withheld so far, used to rebuild the Initial resend after a
  Retry is adopted. -/
  initialCryptoData : Bytes := []
  pendingCrypto : List (EncryptionLevel × Bytes) := []
  /-- Read-credit updates (`MAX_STREAM_DATA`/`MAX_DATA`) waiting for a usable 1-RTT send; flushed
  into an application-space datagram after an open-state event when sending is admitted. -/
  pendingCreditFrames : List Frame := []
  deriving Repr, DecidableEq, BEq

/-- Earliest of two optional deadlines. -/
def minOption : Option Time → Option Time → Option Time
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

/-- Earliest deadline of one packet-number space: its loss time or PTO deadline. -/
def PacketSpace.nextDeadline (s : PacketSpace) : Option Time :=
  minOption s.recovery.lossTime s.recovery.ptoDeadline

namespace State

/-- Record CRYPTO bytes emitted or withheld at an encryption level for a later Retry resend of
Initial data. -/
def noteInitialCrypto {S : Type} (st : State S) (level : EncryptionLevel) (data : Bytes) :
    State S :=
  match level with
  | .initial => { st with initialCryptoData := st.initialCryptoData ++ data }
  | _ => st

/-- The packet-number space state for a space. -/
def packetSpace (st : State S) (space : PacketNumberSpace) : PacketSpace :=
  match space with
  | .initial => st.initialSpace
  | .handshake => st.handshakeSpace
  | .application => st.applicationSpace

/-- Replace the packet-number space state for a space. -/
def withPacketSpace (st : State S) (space : PacketNumberSpace) (v : PacketSpace) : State S :=
  match space with
  | .initial => { st with initialSpace := v }
  | .handshake => { st with handshakeSpace := v }
  | .application => { st with applicationSpace := v }

/-- The key-table entry at an encryption level. -/
def keysAt (st : State S) (level : EncryptionLevel) : LevelKeys :=
  st.keys.get level

/-- Remaining anti-amplification send allowance before peer address validation
(`3 * bytesReceived - bytesSent`, saturating at zero). A validated peer lifts the bound. -/
def antiAmplificationBudget (st : State S) : Nat :=
  3 * st.bytesReceived - st.bytesSent

/-- PTO deadline of a packet-number space. -/
def ptoDeadline (st : State S) (space : PacketNumberSpace) : Option Time :=
  (st.packetSpace space).recovery.ptoDeadline

/-- Earliest armed timer deadline across idle and per-space recovery timers while open, or the
closing drain deadline while closing. A closed connection has no armed timers. -/
def nextDeadline (st : State S) : Option Time :=
  match st.status with
  | .closed => none
  | .closing => st.closingDeadline
  | _ =>
      let d0 := minOption st.idleDeadline st.initialSpace.nextDeadline
      let d1 := minOption d0 st.handshakeSpace.nextDeadline
      minOption d1 st.applicationSpace.nextDeadline

/-- Accepted peer streams waiting for the application. -/
def acceptedStreams (st : State S) : List StreamId :=
  st.streams.acceptedStreams

/-- Unread contiguous bytes available on a stream. -/
def streamDataAvailable (st : State S) (sid : StreamId) : Bytes :=
  st.streams.streamDataAvailable sid

/-- The stream table. -/
def streamTable (st : State S) : StreamTable := st.streams

/-- Structural invariant of connection state: every packet-number space and the stream table are
well-formed, anti-amplification holds until peer address validation, a closed connection records
its close reason, and the local connection-ID manager satisfies its structural invariant. -/
def WellFormed (st : State S) : Prop :=
  PacketSpace.WellFormed st.initialSpace
    ∧ PacketSpace.WellFormed st.handshakeSpace
    ∧ PacketSpace.WellFormed st.applicationSpace
    ∧ StreamTable.WellFormed st.streams
    ∧ (st.peerAddressValidated = true ∨ st.bytesSent ≤ 3 * st.bytesReceived)
    ∧ (st.status = .closed → st.closeInfo.isSome)
    ∧ connectionIdsStructuralWellFormed st.localConnectionIds

instance {S : Type} (st : State S) : Decidable (State.WellFormed st) := by
  unfold State.WellFormed
  infer_instance

end State

end Engine
end Connection
end Quic
