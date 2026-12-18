import Quic.Error
import Quic.Varint
import Quic.Frame
import Quic.Stream.Id
import Quic.Stream.Send
import Quic.Stream.Receive

/-!
# Receive stream data reassembly (RFC 9000 §2.2, §4)

This module layers receive-side reassembly and final-size consistency over the receiving stream
state machine. A `RecvData` holds the `RecvStream` transition state, the buffered `Segment`s in
non-decreasing offset order, and the contiguous prefix reassembled so far.

`RecvData.receiveData` delegates the stream state transition to `RecvStream.receiveData` with the
payload length; a refusal carries the same typed error and changes nothing. On acceptance it
stores a non-empty payload as a `Segment` sorted by offset (overlapping and duplicate segments
are kept as retransmission-tolerant storage) and advances `contiguous` only as far as the sorted
segments cover without a gap. `RecvData.receiveReset` delegates to `RecvStream.receiveReset`,
enters the terminal reset state on acceptance, discards buffered segments, and preserves the
already-established contiguous prefix.

`RecvData.consumeFrame` routes a STREAM frame for the matching stream ID through
`RecvData.receiveData` at the frame's offset, FIN flag, and payload, refusing any other frame or
a mismatched stream ID with `.invalidTransition`. `StreamId.toVarint` maps a stream ID's bounded
62-bit value to its canonical `Varint`.

`SendStream.produceStreamFrame` produces a STREAM frame carrying the sender's stream ID,
current send offset, payload, and FIN flag while advancing the sender through
`SendStream.send`. An offset at or above `2^62` is refused with `.offsetOutOfRange`, and any
refusal changes nothing.

`StreamIdSpace.updateMaxStreams` records a non-decreasing stream-count credit and refuses a
decrease with `.flowControlExceeded`. `StreamIdSpace.produceMaxStreamsFrame` emits a
`MAX_STREAMS` frame for the space's bidi/uni kind within the `2^60` stream-count bound,
refusing decreases and over-bound limits without state. `StreamIdSpace.consumeMaxStreamsFrame`
accepts only a `MAX_STREAMS` frame whose bidi flag matches the space kind, applying
`updateMaxStreams`; mismatched flags and other frames are refused with `.invalidTransition`.

Every operation returns `Except StreamError ...`; a refusal carries no state and therefore leaves
the caller's value unchanged.
-/

namespace Quic

/-- One received stream-data range: a payload stored at a stream offset. -/
structure Segment where
  offset : Nat
  data : Bytes
  deriving Repr, DecidableEq, BEq

namespace Segment

/-- The first stream offset after `seg`'s payload. -/
def endOffset (seg : Segment) : Nat := seg.offset + seg.data.length

end Segment

namespace StreamId

/-- Map a stream ID's bounded 62-bit value to its canonical `Varint` representation. -/
def toVarint (id : StreamId) : Varint :=
  ⟨id.value, id.isLt⟩

end StreamId

/-- Receive-side stream data: the underlying stream state, the buffered segments ordered by
offset, and the reassembled contiguous prefix length. -/
structure RecvData where
  stream : RecvStream
  segments : List Segment
  contiguous : Nat
  deriving Repr, DecidableEq, BEq

/-- Length of the contiguous prefix covered by sorted segments, starting from `acc`.

Scanning segments in order, a segment that begins at or before `acc` extends the prefix to the
larger of `acc` and its end offset; the first segment beginning after `acc` is a gap and scanning
stops. -/
def contiguousEnd : List Segment → Nat → Nat
  | [], acc => acc
  | seg :: rest, acc =>
      if seg.offset ≤ acc then
        contiguousEnd rest (max acc seg.endOffset)
      else
        acc

/-- Insert `seg` into an offset-sorted segment list, keeping non-decreasing offset order.
Overlapping and duplicate offsets are retained. -/
def insertSegment (seg : Segment) (segs : List Segment) : List Segment :=
  match segs with
  | [] => [seg]
  | s :: rest =>
      if seg.offset ≤ s.offset then
        seg :: segs
      else
        s :: insertSegment seg rest

namespace RecvData

/-- Structural consistency of a reassembly buffer with its stream state: the highest offset stays
within the receive limit and any known final size, the contiguous prefix and every buffered
segment end within the highest offset, and segments are ordered by offset. -/
def Invariant (d : RecvData) : Prop :=
  d.stream.highestOffset ≤ d.stream.maxData
    ∧ (∀ f, d.stream.finalSize = some f → d.stream.highestOffset ≤ f)
    ∧ d.contiguous ≤ d.stream.highestOffset
    ∧ (∀ seg, seg ∈ d.segments → seg.endOffset ≤ d.stream.highestOffset)
    ∧ d.segments.Pairwise (fun a b => a.offset ≤ b.offset)

/-- A fresh receiving buffer at offset zero with receive limit `maxData`. -/
def initial (maxData : Nat) : RecvData :=
  { stream := { state := .recv, highestOffset := 0, finalSize := none,
                maxData := maxData, resetCode := none },
    segments := [],
    contiguous := 0 }

/-- Receive `data` at stream `offset`, optionally with FIN.

The stream transition is `RecvStream.receiveData` with the payload length, so refusals return the
same typed error and change nothing. On acceptance a non-empty payload is inserted as a sorted
segment (overlaps and duplicates are retained), and `contiguous` becomes the larger of its
previous value and the contiguous prefix of the updated segment list. -/
def receiveData (d : RecvData) (offset : Nat) (data : Bytes) (fin : Bool) :
    Except StreamError RecvData :=
  match RecvStream.receiveData d.stream offset data.length fin with
  | .error e => .error e
  | .ok stream' =>
      let segs' :=
        if data.length = 0 then d.segments
        else insertSegment { offset := offset, data := data } d.segments
      .ok { stream := stream'
            segments := segs'
            contiguous := max d.contiguous (contiguousEnd segs' 0) }

/-- Receive a RESET_STREAM frame with application error code `code` and final size `finalSize`.

The stream transition is `RecvStream.receiveReset`, so refusals return the same typed error and
change nothing. On acceptance the stream enters the terminal reset state, buffered segments are
discarded, and `contiguous` is preserved. -/
def receiveReset (d : RecvData) (code : Varint) (finalSize : Nat) :
    Except StreamError RecvData :=
  match RecvStream.receiveReset d.stream code finalSize with
  | .error e => .error e
  | .ok stream' =>
      .ok { stream := stream'
            segments := []
            contiguous := d.contiguous }

/-- Consume frame `f` on the receive path for stream `sid`.

Accepts only a `.stream` frame whose stream ID equals `sid.value`, applying the frame's offset,
payload, and FIN flag through `RecvData.receiveData`. Any other frame type or a stream ID
mismatch is refused with `.invalidTransition`; a refusal carries no state. -/
def consumeFrame (sid : StreamId) (d : RecvData) (f : Frame) :
    Except StreamError RecvData :=
  match f with
  | .stream fid offset fin data =>
      if fid.value = sid.value then
        RecvData.receiveData d offset.value data fin
      else
        .error .invalidTransition
  | _ => .error .invalidTransition

end RecvData

namespace SendStream

/-- Produce a STREAM frame for `sid` carrying `data` and FIN flag `fin` from sender `s`.

The sender's current offset must fit a 62-bit varint; otherwise production is refused with
`.offsetOutOfRange`. On success the transition is `SendStream.send s data.length fin`, and the
returned frame carries `sid.toVarint`, the pre-send offset, `fin`, and `data` together with the
updated sender state. A refusal carries no state. -/
def produceStreamFrame (s : SendStream) (sid : StreamId) (data : Bytes) (fin : Bool) :
    Except StreamError (Frame × SendStream) :=
  if h : s.nextOffset < 2 ^ 62 then
    match SendStream.send s data.length fin with
    | .error e => .error e
    | .ok s' => .ok (.stream sid.toVarint ⟨s.nextOffset, h⟩ fin data, s')
  else
    .error .offsetOutOfRange

end SendStream

namespace StreamIdSpace

/-- Raise the peer-granted stream-count credit to `limit`.

A decrease (`limit < s.maxStreams`) is refused with `.flowControlExceeded`; otherwise the new
limit is recorded with the endpoint, kind, and next index unchanged. -/
def updateMaxStreams (s : StreamIdSpace) (limit : Nat) :
    Except StreamError StreamIdSpace :=
  if limit < s.maxStreams then
    .error .flowControlExceeded
  else
    .ok { s with maxStreams := limit }

/-- Produce a `MAX_STREAMS` frame granting `limit` streams for `s`'s stream kind.

A decrease is refused with `.flowControlExceeded` and a limit above `2^60` with
`.streamIdBoundExceeded`; otherwise the frame carries the space's `bidi` flag and `limit` as a
canonical `Varint`, together with the updated space. A refusal carries no state. -/
def produceMaxStreamsFrame (s : StreamIdSpace) (limit : Nat) :
    Except StreamError (Frame × StreamIdSpace) :=
  if limit < s.maxStreams then
    .error .flowControlExceeded
  else if h : limit ≤ 2 ^ 60 then
    .ok (.maxStreams (s.kind == .bidi) ⟨limit, Nat.lt_of_le_of_lt h (by decide)⟩,
      { s with maxStreams := limit })
  else
    .error .streamIdBoundExceeded

/-- Consume a `MAX_STREAMS` frame on the credit path for space `s`.

Accepts only a `.maxStreams` frame whose bidi flag matches `s.kind == .bidi`, applying
`updateMaxStreams` to the frame's value; a mismatched flag, any other frame type, or a decrease
is refused with `.invalidTransition` or `.flowControlExceeded` and carries no state. -/
def consumeMaxStreamsFrame (s : StreamIdSpace) (f : Frame) :
    Except StreamError StreamIdSpace :=
  match f with
  | .maxStreams bidi n =>
      if bidi = (s.kind == .bidi) then
        updateMaxStreams s n.value
      else
        .error .invalidTransition
  | _ => .error .invalidTransition

end StreamIdSpace

end Quic
