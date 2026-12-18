import Quic.Error
import Quic.Stream.Id

/-!
# Connection and per-stream flow-control accounting (RFC 9000 §4)

A `FlowTable` records the connection-level `MAX_DATA` credit and the highest end offset
accounted for on each stream. One table is used per direction (sending or receiving), so the same
structure and transition work for either endpoint direction.

`FlowTable.advance` accounts a stream's end offset. It refuses an offset above the per-stream
`MAX_STREAM_DATA` limit (`streamLimit`) or, once only the increase over that stream's current
highest offset is charged, a connection total above `maxData`. Retransmitted or overlapping
offsets whose end lies at or below the recorded highest offset charge nothing and leave the table
unchanged, and other streams are preserved. Stored limits never decrease: `advance` leaves
`maxData` untouched and only raises per-stream highest offsets, so a caller that receives a
`MAX_DATA` or `MAX_STREAM_DATA` increase raises the stored/granted limit and never lowers one.
-/

namespace Quic

/-- Connection flow-control accounting for one direction.

`maxData` is the peer-granted connection `MAX_DATA` limit and `offsets` holds one highest end
offset per stream. The field is a list of pairs rather than a map so the core stays free of
container-library choices; `WellFormed` states that stream keys are unique. -/
structure FlowTable where
  maxData : Nat
  offsets : List (StreamId × Nat)
  deriving Repr, DecidableEq, BEq

namespace FlowTable

/-- Highest offset recorded for `sid` in an offset list, or `0` when the stream is absent. -/
def highestList : List (StreamId × Nat) → StreamId → Nat
  | [], _ => 0
  | (s, o) :: rest, sid => if s = sid then o else highestList rest sid

/-- Sum of the recorded stream highest offsets in an offset list. -/
def totalList : List (StreamId × Nat) → Nat
  | [] => 0
  | (_, o) :: rest => o + totalList rest

/-- Replace `sid`'s recorded offset, or append it when the stream is not yet recorded. -/
def setOffset (offsets : List (StreamId × Nat)) (sid : StreamId) (offset : Nat) :
    List (StreamId × Nat) :=
  match offsets with
  | [] => [(sid, offset)]
  | (s, o) :: rest =>
      if s = sid then (sid, offset) :: rest
      else (s, o) :: setOffset rest sid offset

/-- The highest end offset recorded for stream `sid` (zero when absent). -/
def highest (t : FlowTable) (sid : StreamId) : Nat :=
  highestList t.offsets sid

/-- The connection-wide total of recorded stream highest offsets. -/
def total (t : FlowTable) : Nat :=
  totalList t.offsets

/-- Stream keys in `t.offsets` are unique. -/
abbrev WellFormed (t : FlowTable) : Prop :=
  (t.offsets.map (fun p => p.1)).Nodup

/-- Account `newOffset` on stream `sid` under the per-stream limit `streamLimit`.

The offset must not exceed `streamLimit` and the connection total may not exceed `maxData` after
charging only the increase over `sid`'s previous highest offset. Both refusals return
`.flowControlExceeded` and leave the table untouched. A non-increasing offset (retransmission or
overlap) succeeds with the table unchanged; a positive increase records the new highest offset
and preserves every other stream's offset. -/
def advance (t : FlowTable) (sid : StreamId) (newOffset streamLimit : Nat) :
    Except StreamError FlowTable :=
  if streamLimit < newOffset then
    .error .flowControlExceeded
  else
    let current := t.highest sid
    let next := max current newOffset
    let delta := next - current
    if t.maxData < t.total + delta then
      .error .flowControlExceeded
    else if delta = 0 then
      .ok t
    else
      .ok { t with offsets := setOffset t.offsets sid next }

end FlowTable

end Quic
