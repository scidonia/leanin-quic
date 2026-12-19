import Quic.Connection.Engine.Types

/-!
# Stream multiplexing and flow control operations

This module implements `StreamTable` operations over the delivered `Quic.Stream` core:
applying the peer's transport parameters to send credit and per-stream limits, opening local
streams within the peer-granted `MAX_STREAMS` credit, accepting peer streams, opening peer
streams implicitly up to a received stream index within the local stream limit, reading
contiguous reassembled bytes and FIN, writing STREAM frames within the per-stream and
connection send limits, finishing, resetting, stopping sending, replenishing receive flow
credit with `MAX_DATA`/`MAX_STREAM_DATA` updates, and handling received stream and flow-control
frames (`STREAM`, `RESET_STREAM`, `STOP_SENDING`, `MAX_DATA`, `MAX_STREAM_DATA`, `MAX_STREAMS`,
`DATA_BLOCKED`, `STREAM_DATA_BLOCKED`, `STREAMS_BLOCKED`). Non-increasing `MAX_DATA`,
`MAX_STREAM_DATA`, and `MAX_STREAMS` updates are ignored as no-ops with flow state unchanged;
only strictly greater values raise a limit.

Every operation returns `Except StreamError ...`; a refusal carries no state, so the caller's
table is unchanged.
-/

namespace Quic
namespace Connection
namespace Engine

namespace StreamTable

/-- Convert a natural number to a QUIC varint when it fits below `2^62`. -/
private def varintOfNat? (n : Nat) : Option Varint :=
  match Varint.ofNat? n with
  | .ok v => some v
  | .error _ => none

/-- Replace the entry with stream ID `sid`, preserving entry order. -/
private def replaceEntry : List StreamEntry → StreamId → StreamEntry → List StreamEntry
  | [], _, _ => []
  | e :: rest, sid, newEntry =>
      if e.id == sid then newEntry :: rest else e :: replaceEntry rest sid newEntry

/-- A fresh sending half with send limit `maxData`. -/
private def freshSend (maxData : Nat) : SendStream :=
  { state := .ready, nextOffset := 0, finalSize := none, maxData := maxData,
    resetCode := none }

/-- Whether `entry` carries a receive half for the local endpoint. -/
def receiveCapable (t : StreamTable) (entry : StreamEntry) : Bool :=
  entry.kind == .bidi || !(entry.initiator == t.role)

/-- Apply the peer's transport parameters to the stream table: peer-granted connection and
per-stream send limits, peer-granted `MAX_STREAMS` credit for locally initiated streams, and
the peer's initial per-stream send limits for peer-initiated and locally initiated streams. -/
def applyPeerTransportParameters (t : StreamTable) (peerTp : TransportParameters) : StreamTable :=
  { t with
      localBidi := { t.localBidi with maxStreams := tpValue peerTp.initialMaxStreamsBidi }
      localUni := { t.localUni with maxStreams := tpValue peerTp.initialMaxStreamsUni }
      peerBidiLocalDataLimit := tpValue peerTp.initialMaxStreamDataBidiLocal
      peerBidiRemoteDataLimit := tpValue peerTp.initialMaxStreamDataBidiRemote
      peerUniDataLimit := tpValue peerTp.initialMaxStreamDataUni
      sendFlow := { t.sendFlow with maxData := tpValue peerTp.initialMaxData } }

/-- Open a locally initiated stream of `kind`.

Allocation uses `StreamIdSpace.allocate` within the peer-granted `MAX_STREAMS` credit and
advances only the chosen local stream-ID space. The new stream is accepted, has a sending half
limited by the peer's corresponding initial stream-data limit, and for bidirectional streams a
receiving half limited by the local `initial_max_stream_data_bidi_local`. A refusal leaves the
table unchanged. -/
def openStream (t : StreamTable) (kind : StreamType) :
    Except StreamError (StreamId × StreamTable) :=
  let space := t.localSpace kind
  match space.allocate with
  | .error e => .error e
  | .ok (sid, space') =>
      if t.hasStream sid then
        .error .invalidTransition
      else
        let sendLimit :=
          match kind with
          | .bidi => t.peerBidiRemoteDataLimit
          | .uni => t.peerUniDataLimit
        let recvLimit :=
          match kind with
          | .bidi => t.localBidiLocalLimit
          | .uni => 0
        let entry : StreamEntry :=
          { id := sid
            kind := kind
            initiator := t.role
            send := some (freshSend sendLimit)
            recv := RecvData.initial recvLimit
            readOffset := 0
            finSeen := false
            finDelivered := false
            finalSize := none
            resetCode := none
            stopSendingCode := none
            accepted := true }
        let t' :=
          match kind with
          | .bidi => { t with localBidi := space', entries := t.entries ++ [entry] }
          | .uni => { t with localUni := space', entries := t.entries ++ [entry] }
        .ok (sid, t')

/-- Accept the oldest queued peer stream, mark it accepted, and remove it from the queue.
Refuses with `.invalidTransition` when the queue is empty. -/
def acceptStream (t : StreamTable) : Except StreamError (StreamId × StreamTable) :=
  match t.acceptQueue with
  | [] => .error .invalidTransition
  | sid :: rest =>
      match t.findEntry sid with
      | none => .error .invalidTransition
      | some e =>
          .ok (sid, { t with
                        acceptQueue := rest
                        entries := replaceEntry t.entries sid { e with accepted := true } })

/-- Read up to `maxBytes` unread contiguous reassembled bytes from stream `sid`, advancing the
stream's read offset. The boolean is `true` exactly once when the known final size has been
reached and the FIN has not yet been delivered. A reset or send-only stream yields no bytes and
no FIN; reading a reset stream leaves the table unchanged. -/
def read (t : StreamTable) (sid : StreamId) (maxBytes : Nat) :
    Except StreamError (Bytes × Bool × StreamTable) :=
  match t.findEntry sid with
  | none => .error .invalidTransition
  | some e =>
      if !(receiveCapable t e) then
        .error .invalidTransition
      else if e.recv.stream.state == .reset then
        .ok ([], false, t)
      else
        let available := (contiguousBytes e.recv).drop e.readOffset
        let data := available.take maxBytes
        let newOffset := e.readOffset + data.length
        let fin :=
          match e.recv.stream.finalSize with
          | some f => decide (f ≤ newOffset) && !e.finDelivered
          | none => false
        let e' :=
          { e with
              readOffset := newOffset
              finSeen := e.finSeen || fin
              finDelivered := e.finDelivered || fin }
        .ok (data, fin, { t with entries := replaceEntry t.entries sid e' })

/-- Write `data` (optionally with FIN) to the sending half of stream `sid`, producing one
STREAM frame.

The stream's current send offset must not trail the connection flow table's recorded highest
offset for the stream; the send state machine checks the per-stream limit and the connection
flow table checks the connection limit. On success the send offset advances and the connection
send flow table records the new offset; a refusal leaves the table unchanged. -/
def write (t : StreamTable) (sid : StreamId) (data : Bytes) (fin : Bool) :
    Except StreamError (StreamTable × List Frame) :=
  match t.findEntry sid with
  | none => .error .invalidTransition
  | some e =>
      match e.send with
      | none => .error .invalidTransition
      | some s =>
          if decide (s.nextOffset < t.sendFlow.highest sid) then
            .error .flowControlExceeded
          else
            match SendStream.produceStreamFrame s sid data fin with
            | .error err => .error err
            | .ok (frame, s') =>
                match FlowTable.advance t.sendFlow sid s'.nextOffset s'.maxData with
                | .error err => .error err
                | .ok flow' =>
                    .ok ({ t with
                            sendFlow := flow'
                            entries :=
                              replaceEntry t.entries sid { e with send := some s' } },
                         [frame])

/-- Finish stream `sid` by writing an empty payload with FIN. -/
def finish (t : StreamTable) (sid : StreamId) : Except StreamError (StreamTable × List Frame) :=
  write t sid [] true

/-- Reset the sending half of stream `sid` with application error code `code`, producing a
RESET_STREAM frame carrying the resulting final size. -/
def reset (t : StreamTable) (sid : StreamId) (code : Varint) :
    Except StreamError (StreamTable × List Frame) :=
  match t.findEntry sid with
  | none => .error .invalidTransition
  | some e =>
      match e.send with
      | none => .error .invalidTransition
      | some s =>
          match SendStream.reset s code with
          | .error err => .error err
          | .ok s' =>
              let finalSize :=
                match s'.finalSize with
                | some f => f
                | none => s'.nextOffset
              match varintOfNat? finalSize with
              | none => .error .offsetOutOfRange
              | some fv =>
                  .ok ({ t with
                          entries :=
                            replaceEntry t.entries sid { e with send := some s' } },
                       [.resetStream sid.toVarint code fv])

/-- Send STOP_SENDING for stream `sid` with application error code `code`, recording the code
on the stream entry. Only receive-capable streams may be stopped. -/
def stopSending (t : StreamTable) (sid : StreamId) (code : Varint) :
    Except StreamError (StreamTable × List Frame) :=
  match t.findEntry sid with
  | none => .error .invalidTransition
  | some e =>
      if !(receiveCapable t e) then
        .error .invalidTransition
      else
        .ok ({ t with
                entries := replaceEntry t.entries sid { e with stopSendingCode := some code } },
             [.stopSending sid.toVarint code])

/-- Extend stream `sid`'s per-stream receive limit and the connection receive limit by
`consumed` bytes just read by the application, producing a `MAX_STREAM_DATA` and `MAX_DATA`
frame advertising the new limits. -/
def replenishReadCredit (t : StreamTable) (sid : StreamId) (consumed : Nat) :
    Except StreamError (StreamTable × List Frame) :=
  match t.findEntry sid with
  | none => .error .invalidTransition
  | some e =>
      let newStreamLimit := e.recv.stream.maxData + consumed
      let newConnLimit := t.recvFlow.maxData + consumed
      match varintOfNat? newStreamLimit, varintOfNat? newConnLimit with
      | some sidLimit, some connLimit =>
          let recv' :=
            { e.recv with stream := { e.recv.stream with maxData := newStreamLimit } }
          let e' := { e with recv := recv' }
          .ok ({ t with
                  entries := replaceEntry t.entries sid e'
                  recvFlow := { t.recvFlow with maxData := newConnLimit } },
               [.maxStreamData sid.toVarint sidLimit, .maxData connLimit])
      | _, _ => .error .offsetOutOfRange

/-- Per-stream receive limit for a peer-initiated stream of `kind`. -/
private def peerRecvLimit (t : StreamTable) (kind : StreamType) : Nat :=
  match kind with
  | .bidi => t.localBidiRemoteLimit
  | .uni => t.localUniLimit

/-- Construct a fresh peer-initiated stream entry for `initiator`, `kind`, index `idx`. -/
private def mkPeerEntry (t : StreamTable) (initiator : Endpoint) (kind : StreamType)
    (idx : Nat) : Except StreamError (StreamId × StreamEntry) :=
  match StreamId.ofParts initiator kind idx with
  | .error e => .error e
  | .ok sid =>
      let send? :=
        match kind with
        | .bidi => some (freshSend t.peerBidiLocalDataLimit)
        | .uni => none
      .ok (sid, { id := sid
                  kind := kind
                  initiator := initiator
                  send := send?
                  recv := RecvData.initial (peerRecvLimit t kind)
                  readOffset := 0
                  finSeen := false
                  finDelivered := false
                  finalSize := none
                  resetCode := none
                  stopSendingCode := none
                  accepted := false })

/-- Add one peer-initiated stream at index `idx`, queueing it for acceptance when new, and
advance the opened count for its class. An entry already present is left in place. -/
private def addPeerStream (t : StreamTable) (initiator : Endpoint) (kind : StreamType)
    (idx : Nat) : Except StreamError StreamTable :=
  match mkPeerEntry t initiator kind idx with
  | .error e => .error e
  | .ok (sid, entry) =>
      let t1 :=
        match kind with
        | .bidi => { t with peerBidiOpened := max t.peerBidiOpened (idx + 1) }
        | .uni => { t with peerUniOpened := max t.peerUniOpened (idx + 1) }
      if t1.hasStream sid then
        .ok t1
      else
        .ok { t1 with
                entries := t1.entries ++ [entry]
                acceptQueue := t1.acceptQueue ++ [sid] }

/-- Open peer streams for indices `startIdx` through `endIdx` with fuel on the count. -/
private def openPeerRange (fuel : Nat) (t : StreamTable) (initiator : Endpoint)
    (kind : StreamType) (startIdx endIdx : Nat) : Except StreamError StreamTable :=
  match fuel with
  | 0 =>
      if startIdx ≤ endIdx then .error .streamIdBoundExceeded else .ok t
  | fuel + 1 =>
      if startIdx > endIdx then
        .ok t
      else
        match addPeerStream t initiator kind startIdx with
        | .error e => .error e
        | .ok t' => openPeerRange fuel t' initiator kind (startIdx + 1) endIdx

/-- Ensure the peer-initiated stream `sid` exists, opening its class implicitly up to `sid`'s
index within the local peer-stream limit. -/
private def ensurePeerOpened (t : StreamTable) (sid : StreamId) :
    Except StreamError StreamTable :=
  let kind := sid.kind
  let limit :=
    match kind with
    | .bidi => t.peerBidiLimit
    | .uni => t.peerUniLimit
  let idx := sid.index
  if idx ≥ limit then
    .error .streamLimitExceeded
  else
    let opened :=
      match kind with
      | .bidi => t.peerBidiOpened
      | .uni => t.peerUniOpened
    if opened ≤ idx then
      openPeerRange (idx - opened + 1) t sid.initiator kind opened idx
    else if t.hasStream sid then
      .ok t
    else
      addPeerStream t sid.initiator kind idx

/-- Ensure `sid` has an entry: a locally initiated stream must already be open, while a
peer-initiated stream is implicitly opened up to its index. -/
private def ensureStream (t : StreamTable) (sid : StreamId) :
    Except StreamError StreamTable :=
  if sid.initiator == t.role then
    if t.hasStream sid then .ok t else .error .invalidTransition
  else
    ensurePeerOpened t sid

/-- Receive a STREAM frame on stream `sid`. -/
private def receiveStreamFrame (t : StreamTable) (sid : StreamId) (offset : Varint)
    (fin : Bool) (data : Bytes) :
    Except StreamError (StreamTable × List Frame × List Action) :=
  match ensureStream t sid with
  | .error e => .error e
  | .ok t1 =>
      match t1.findEntry sid with
      | none => .error .invalidTransition
      | some e =>
          if !(receiveCapable t1 e) then
            .error .invalidTransition
          else
            match RecvData.receiveData e.recv offset.value data fin with
            | .error err => .error err
            | .ok recv' =>
                match FlowTable.advance t1.recvFlow sid recv'.stream.highestOffset
                    recv'.stream.maxData with
                | .error err => .error err
                | .ok recvFlow' =>
                    let e' :=
                      { e with
                          recv := recv'
                          finalSize := recv'.stream.finalSize
                          finSeen := e.finSeen || fin }
                    .ok ({ t1 with
                            recvFlow := recvFlow'
                            entries := replaceEntry t1.entries sid e' }, [], [])

/-- Receive a RESET_STREAM frame on stream `sid`. -/
private def receiveResetFrame (t : StreamTable) (sid : StreamId) (code : Varint)
    (finalSize : Varint) :
    Except StreamError (StreamTable × List Frame × List Action) :=
  match ensureStream t sid with
  | .error e => .error e
  | .ok t1 =>
      match t1.findEntry sid with
      | none => .error .invalidTransition
      | some e =>
          if !(receiveCapable t1 e) then
            .error .invalidTransition
          else
            match RecvData.receiveReset e.recv code finalSize.value with
            | .error err => .error err
            | .ok recv' =>
                match FlowTable.advance t1.recvFlow sid finalSize.value recv'.stream.maxData with
                | .error err => .error err
                | .ok recvFlow' =>
                    let e' :=
                      { e with
                          recv := recv'
                          finalSize := some finalSize.value
                          resetCode := some code }
                    .ok ({ t1 with
                            recvFlow := recvFlow'
                            entries := replaceEntry t1.entries sid e' },
                         [], [.streamReset sid code])

/-- Receive a STOP_SENDING frame on stream `sid`: reset the sending half through
`SendStream.onStopSending`, producing a RESET_STREAM frame when the send state transitions to
reset, and deliver a `streamStopped` action. -/
private def receiveStopSendingFrame (t : StreamTable) (sid : StreamId) (code : Varint) :
    Except StreamError (StreamTable × List Frame × List Action) :=
  match ensureStream t sid with
  | .error e => .error e
  | .ok t1 =>
      match t1.findEntry sid with
      | none => .error .invalidTransition
      | some e =>
          match e.send with
          | none => .error .invalidTransition
          | some s =>
              match SendStream.onStopSending s code with
              | .error err => .error err
              | .ok s' =>
                  let wasReset := s.state == .reset
                  let nowReset := s'.state == .reset
                  let e' := { e with send := some s', stopSendingCode := some code }
                  let t2 := { t1 with entries := replaceEntry t1.entries sid e' }
                  if !wasReset && nowReset then
                    let finalSize :=
                      match s'.finalSize with
                      | some f => f
                      | none => s'.nextOffset
                    match varintOfNat? finalSize with
                    | none => .error .offsetOutOfRange
                    | some fv =>
                        .ok (t2, [.resetStream sid.toVarint code fv],
                          [.streamStopped sid code])
                  else
                    .ok (t2, [], [.streamStopped sid code])

/-- Receive a MAX_DATA frame: a strictly greater value raises the connection send limit; a
value at or below the current limit is ignored with the flow state unchanged (RFC 9000 §4.1). -/
private def receiveMaxDataFrame (t : StreamTable) (limit : Varint) :
    Except StreamError (StreamTable × List Frame × List Action) :=
  if limit.value ≤ t.sendFlow.maxData then
    .ok (t, [], [])
  else
    .ok ({ t with sendFlow := { t.sendFlow with maxData := limit.value } }, [], [])

/-- Receive a MAX_STREAM_DATA frame: an absent or send-less stream is refused; a strictly
greater value raises stream `sid`'s send limit; a value at or below the current stream limit is
ignored with the send limit unchanged (RFC 9000 §4.1). -/
private def receiveMaxStreamDataFrame (t : StreamTable) (sid : StreamId) (limit : Varint) :
    Except StreamError (StreamTable × List Frame × List Action) :=
  match ensureStream t sid with
  | .error e => .error e
  | .ok t1 =>
      match t1.findEntry sid with
      | none => .error .invalidTransition
      | some e =>
          match e.send with
          | none => .error .invalidTransition
          | some s =>
              if limit.value ≤ s.maxData then
                .ok (t1, [], [])
              else
                .ok ({ t1 with
                        entries :=
                          replaceEntry t1.entries sid
                            { e with send := some { s with maxData := limit.value } } },
                     [], [])

/-- Receive a MAX_STREAMS frame for the matching local stream-ID space: a strictly greater
value raises the peer-granted credit; a value at or below that space's current limit is ignored
with both local spaces unchanged (RFC 9000 §4.6). -/
private def receiveMaxStreamsFrame (t : StreamTable) (bidi : Bool) (limit : Varint) :
    Except StreamError (StreamTable × List Frame × List Action) :=
  if bidi then
    if limit.value ≤ t.localBidi.maxStreams then
      .ok (t, [], [])
    else
      match t.localBidi.updateMaxStreams limit.value with
      | .error e => .error e
      | .ok space => .ok ({ t with localBidi := space }, [], [])
  else
    if limit.value ≤ t.localUni.maxStreams then
      .ok (t, [], [])
    else
      match t.localUni.updateMaxStreams limit.value with
      | .error e => .error e
      | .ok space => .ok ({ t with localUni := space }, [], [])

/-- Receive a DATA_BLOCKED frame, answering with the current connection receive limit. -/
private def receiveDataBlocked (t : StreamTable) :
    Except StreamError (StreamTable × List Frame × List Action) :=
  match varintOfNat? t.recvFlow.maxData with
  | none => .error .offsetOutOfRange
  | some limit => .ok (t, [.maxData limit], [])

/-- Receive a STREAM_DATA_BLOCKED frame, answering with the stream's current receive limit. -/
private def receiveStreamDataBlocked (t : StreamTable) (sid : StreamId) :
    Except StreamError (StreamTable × List Frame × List Action) :=
  match ensureStream t sid with
  | .error e => .error e
  | .ok t1 =>
      match t1.findEntry sid with
      | none => .error .invalidTransition
      | some e =>
          if !(receiveCapable t1 e) then
            .error .invalidTransition
          else
            match varintOfNat? e.recv.stream.maxData with
            | none => .error .offsetOutOfRange
            | some limit => .ok (t1, [.maxStreamData sid.toVarint limit], [])

/-- Receive a STREAMS_BLOCKED frame, answering with the current peer stream-count limit. -/
private def receiveStreamsBlocked (t : StreamTable) (bidi : Bool) :
    Except StreamError (StreamTable × List Frame × List Action) :=
  let limit :=
    match bidi with
    | true => t.peerBidiLimit
    | false => t.peerUniLimit
  match varintOfNat? limit with
  | none => .error .offsetOutOfRange
  | some v => .ok (t, [.maxStreams bidi v], [])

/-- Apply one received stream or flow-control frame to the table.

Returns the updated table, outgoing frames the endpoint should send in the application space
(response RESET_STREAM for STOP_SENDING and MAX_* answers to blocked frames), and stream
actions to deliver to the application. Any refusal leaves the table unchanged. -/
def receiveFrame (t : StreamTable) (frame : Frame) :
    Except StreamError (StreamTable × List Frame × List Action) :=
  match frame with
  | .stream streamId offset fin data =>
      receiveStreamFrame t ⟨streamId.value, streamId.isLt⟩ offset fin data
  | .resetStream streamId errorCode finalSize =>
      receiveResetFrame t ⟨streamId.value, streamId.isLt⟩ errorCode finalSize
  | .stopSending streamId errorCode =>
      receiveStopSendingFrame t ⟨streamId.value, streamId.isLt⟩ errorCode
  | .maxData limit => receiveMaxDataFrame t limit
  | .maxStreamData streamId limit =>
      receiveMaxStreamDataFrame t ⟨streamId.value, streamId.isLt⟩ limit
  | .maxStreams bidi limit => receiveMaxStreamsFrame t bidi limit
  | .dataBlocked _ => receiveDataBlocked t
  | .streamDataBlocked streamId _ =>
      receiveStreamDataBlocked t ⟨streamId.value, streamId.isLt⟩
  | .streamsBlocked bidi _ => receiveStreamsBlocked t bidi
  | _ => .error .invalidTransition

end StreamTable

end Engine
end Connection
end Quic
