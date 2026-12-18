import Quic.Error

/-!
# Stream IDs and allocation (RFC 9000 §2.1)

A QUIC stream ID is a 62-bit integer whose two low bits identify the stream's initiator and
direction class, and whose remaining 60 bits are the stream index within that class:

* bit 0: `0` for client-initiated streams, `1` for server-initiated streams;
* bit 1: `0` for bidirectional streams, `1` for unidirectional streams.

Each of the four classes has its own `StreamIdSpace`, tracking the next index to allocate and the
peer-granted `MAX_STREAMS` credit. Allocation increments `nextIndex` only and refuses, without
changing state, once the credit is exhausted or the index would leave the 62-bit stream-ID space.
-/

namespace Quic

/-- The endpoint that initiated a stream, or that owns a stream-ID space. -/
inductive Endpoint where
  | client
  | server
  deriving Repr, DecidableEq, BEq

/-- Whether a stream is bidirectional or unidirectional. -/
inductive StreamType where
  | bidi
  | uni
  deriving Repr, DecidableEq, BEq

/-- A QUIC stream ID, bounded to 62 bits. -/
structure StreamId where
  value : Nat
  isLt : value < 2 ^ 62

namespace StreamId

instance : Repr StreamId where
  reprPrec v _ := repr v.value

theorem ext_value {a b : StreamId} (h : a.value = b.value) : a = b := by
  cases a with
  | mk av ah =>
    cases b with
    | mk bv bh =>
      subst h
      congr

instance : DecidableEq StreamId := fun a b =>
  if h : a.value = b.value then
    isTrue (ext_value h)
  else
    isFalse (fun hab => h (congrArg StreamId.value hab))

instance : BEq StreamId := ⟨fun a b => a.value == b.value⟩

/-- The low two bits that encode an initiator and stream type per RFC 9000 §2.1. -/
def classBits (initiator : Endpoint) (kind : StreamType) : Nat :=
  match initiator, kind with
  | .client, .bidi => 0
  | .server, .bidi => 1
  | .client, .uni => 2
  | .server, .uni => 3

/-- The endpoint that initiated the stream (bit 0 of the stream ID). -/
def initiator (id : StreamId) : Endpoint :=
  if id.value % 2 = 0 then .client else .server

/-- Whether the stream is bidirectional or unidirectional (bit 1 of the stream ID). -/
def kind (id : StreamId) : StreamType :=
  if id.value % 4 < 2 then .bidi else .uni

/-- The stream index within its class (the high 60 bits of the stream ID). -/
def index (id : StreamId) : Nat :=
  id.value / 4

/-- Construct a stream ID from an initiator, type and index, refusing an index at or above
`2^60` because the resulting 62-bit value would not fit in the stream-ID space. -/
def ofParts (initiator : Endpoint) (kind : StreamType) (index : Nat) :
    Except StreamError StreamId :=
  let value := index * 4 + classBits initiator kind
  if h : value < 2 ^ 62 then
    .ok ⟨value, h⟩
  else
    .error .streamIdBoundExceeded

end StreamId

/-- An allocator for one stream class: the local endpoint, direction type, next stream index and
the peer-granted `MAX_STREAMS` credit. -/
structure StreamIdSpace where
  endpoint : Endpoint
  kind : StreamType
  nextIndex : Nat
  maxStreams : Nat
  deriving Repr, DecidableEq, BEq

namespace StreamIdSpace

/-- Allocate the next stream ID in this class.

Refuses with `.streamLimitExceeded` once `nextIndex` has reached `maxStreams`, and with
`.streamIdBoundExceeded` once the next index would no longer fit in the 62-bit stream-ID space.
A refusal leaves the state unchanged; a successful allocation advances `nextIndex` by one. -/
def allocate (s : StreamIdSpace) : Except StreamError (StreamId × StreamIdSpace) :=
  if s.maxStreams ≤ s.nextIndex then
    .error .streamLimitExceeded
  else
    match StreamId.ofParts s.endpoint s.kind s.nextIndex with
    | .error err => .error err
    | .ok id => .ok (id, { s with nextIndex := s.nextIndex + 1 })

end StreamIdSpace

end Quic
