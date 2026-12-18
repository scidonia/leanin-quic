import Quic.Error

/-!
# Connection-ID management (RFC 9000 §5.1, §10.3, §19.15)

`ConnectionIds` is the pure connection-ID manager for one local endpoint. It assigns each issued
connection ID a fresh sequence number in the 62-bit QUIC varint sequence space, starting at zero
and strictly increasing. Calling code supplies the connection-ID bytes and the optional
stateless-reset token explicitly; the core stores, validates and compares them as bytes.

Issuing a connection ID (`ConnectionIds.issue`) requires a connection ID of 1 to 20 bytes
(RFC 9000 §19.15 `NEW_CONNECTION_ID`), an absent token or a token of exactly 16 bytes
(RFC 9000 §10.3), a connection ID not previously issued under any other sequence number, a
stateless-reset token not previously issued to any active or retired entry (RFC 9000 §10.3
forbids reusing a stateless-reset token for multiple connection IDs), an active-entry count
below the manager's `activeLimit`, and a sequence number below `2^62`. A refusal returns a
typed `ConnectionIdError` and leaves the manager unchanged, so a refused issue does not consume
a sequence number or an active-entry slot.

Retiring a sequence number (`ConnectionIds.retire`) is terminal: the entry keeps its sequence
number, connection-ID bytes and issued stateless-reset token value while moving to `.retired`.
Retired entries remain recorded so their sequence numbers, connection-ID bytes and issued token
values are never reused. The retained token is history for non-reuse detection only: it is not
lookup-valid after retirement. Unknown sequences are refused with `.unknownSequence`;
already-retired sequences are refused with `.alreadyRetired`.

Active routing (`ConnectionIds.route`) and stateless-reset token lookup
(`ConnectionIds.lookupResetToken`, `ConnectionIds.resetTokenOf`) resolve only `.active` entries.
Read-only observation accessors expose the active entries and count, the retired predicate, the
next sequence number and the sequence-space bound.
-/

namespace Quic

/-- Whether a connection-ID entry is active or retired. Retirement is terminal. -/
inductive ConnectionIdStatus where
  | active
  | retired
  deriving Repr, DecidableEq, BEq

/-- One issued connection ID: its sequence number, bytes, optional stateless-reset token and
status. A retired entry has `status = .retired` and retains its issued stateless-reset token
value as history for non-reuse detection; reset-token observation and lookup remain active-only. -/
structure ConnectionIdEntry where
  sequence : Nat
  connectionId : Bytes
  statelessResetToken : Option Bytes
  status : ConnectionIdStatus
  deriving Repr, DecidableEq, BEq

/-- Transparent connection-ID manager state: the next sequence number to assign, the active-entry
limit, and every issued entry in strictly increasing sequence order. -/
structure ConnectionIds where
  nextSeq : Nat
  activeLimit : Nat
  entries : List ConnectionIdEntry
  deriving Repr, DecidableEq, BEq

namespace ConnectionIds

/-- The exclusive upper bound on connection-ID sequence numbers: `2^62`, the first value outside
the QUIC varint space (RFC 9000 §19.15). -/
def sequenceLimit : Nat := 2 ^ 62

/-- The empty manager with the supplied active-entry limit and next sequence number zero. -/
def empty (activeLimit : Nat) : ConnectionIds :=
  { nextSeq := 0, activeLimit := activeLimit, entries := [] }

def findEntry : List ConnectionIdEntry → Nat → Option ConnectionIdEntry
  | [], _ => none
  | e :: rest, sequence =>
      if e.sequence = sequence then some e else findEntry rest sequence

def hasConnectionId : List ConnectionIdEntry → Bytes → Bool
  | [], _ => false
  | e :: rest, cid =>
      if e.connectionId = cid then true else hasConnectionId rest cid

/-- Whether any entry, active or retired, was issued the supplied stateless-reset token value. -/
def hasResetToken : List ConnectionIdEntry → Bytes → Bool
  | [], _ => false
  | e :: rest, token =>
      match e.statelessResetToken with
      | some bound => if bound = token then true else hasResetToken rest token
      | none => hasResetToken rest token

def tokenShapeValid : Option Bytes → Bool
  | none => true
  | some token => decide (token.length = 16)

def activeList : List ConnectionIdEntry → List ConnectionIdEntry
  | [] => []
  | e :: rest =>
      match e.status with
      | .active => e :: activeList rest
      | .retired => activeList rest

def retireEntry : List ConnectionIdEntry → Nat → List ConnectionIdEntry
  | [], _ => []
  | e :: rest, sequence =>
      if e.sequence = sequence then
        { e with status := .retired } :: rest
      else
        e :: retireEntry rest sequence

def routeList : List ConnectionIdEntry → Bytes → Option ConnectionIdEntry
  | [], _ => none
  | e :: rest, cid =>
      match e.status with
      | .active =>
          if e.connectionId = cid then some e else routeList rest cid
      | .retired => routeList rest cid

def lookupResetTokenList : List ConnectionIdEntry → Bytes → Option ConnectionIdEntry
  | [], _ => none
  | e :: rest, token =>
      match e.status, e.statelessResetToken with
      | .active, some bound =>
          if bound = token then some e else lookupResetTokenList rest token
      | _, _ => lookupResetTokenList rest token

/-- The next sequence number that a successful `issue` will assign. -/
def nextSequence (m : ConnectionIds) : Nat := m.nextSeq

/-- The active entries in issuance (strictly increasing sequence) order. -/
def activeEntries (m : ConnectionIds) : List ConnectionIdEntry :=
  activeList m.entries

/-- The number of active entries. -/
def activeCount (m : ConnectionIds) : Nat :=
  (activeList m.entries).length

/-- Whether `sequence` names an issued entry that is retired. An unknown sequence yields
`false`. -/
def isRetired (m : ConnectionIds) (sequence : Nat) : Bool :=
  match findEntry m.entries sequence with
  | none => false
  | some e =>
      match e.status with
      | .active => false
      | .retired => true

/-- Issue a connection ID from caller-supplied bytes and an optional stateless-reset token.

Refusals, checked in this order, leave `m` unchanged:

1. `.invalidCidLength` when `cid` is empty or longer than 20 bytes (RFC 9000 §19.15);
2. `.invalidTokenLength` when a token is supplied whose length is not 16 bytes
   (RFC 9000 §10.3);
3. `.duplicateConnectionId` when `cid` matches any previously issued entry, active or retired;
4. `.duplicateStatelessResetToken` when a supplied token value was already issued to any
   active or retired entry (RFC 9000 §10.3);
5. `.activeLimitExceeded` when the active-entry count has reached `m.activeLimit`;
6. `.sequenceExhausted` when `m.nextSeq` has reached `sequenceLimit` (`2^62`).

A successful issue returns the new sequence number and appends an `.active` entry, advancing
`nextSeq` by one. -/
def issue (m : ConnectionIds) (cid : Bytes) (token : Option Bytes := none) :
    Except ConnectionIdError (Nat × ConnectionIds) :=
  if cid.length = 0 || cid.length > 20 then
    .error .invalidCidLength
  else if !tokenShapeValid token then
    .error .invalidTokenLength
  else if hasConnectionId m.entries cid then
    .error .duplicateConnectionId
  else if token.elim false (hasResetToken m.entries) then
    .error .duplicateStatelessResetToken
  else if m.activeLimit ≤ activeCount m then
    .error .activeLimitExceeded
  else if sequenceLimit ≤ m.nextSeq then
    .error .sequenceExhausted
  else
    let entry : ConnectionIdEntry :=
      { sequence := m.nextSeq
        connectionId := cid
        statelessResetToken := token
        status := .active }
    .ok (m.nextSeq,
      { m with
        nextSeq := m.nextSeq + 1
        entries := m.entries ++ [entry] })

/-- Retire the entry at `sequence`.

An unknown sequence is refused with `.unknownSequence` and an already-retired sequence with
`.alreadyRetired`. A successful retirement is terminal: the entry stays in place with status
`.retired` and retains its issued stateless-reset token value as history, while `nextSeq` and
every other entry are preserved. -/
def retire (m : ConnectionIds) (sequence : Nat) : Except ConnectionIdError ConnectionIds :=
  match findEntry m.entries sequence with
  | none => .error .unknownSequence
  | some e =>
      match e.status with
      | .retired => .error .alreadyRetired
      | .active => .ok { m with entries := retireEntry m.entries sequence }

/-- Route a destination connection ID to the active entry that issued it. Retired and unknown
connection IDs resolve to `none`. -/
def route (m : ConnectionIds) (cid : Bytes) : Option ConnectionIdEntry :=
  routeList m.entries cid

/-- The stateless-reset token bound to the active entry at `sequence`, or `none` when the
sequence is unknown, retired, or issued without a token. -/
def resetTokenOf (m : ConnectionIds) (sequence : Nat) : Option Bytes :=
  match findEntry m.entries sequence with
  | none => none
  | some e =>
      match e.status, e.statelessResetToken with
      | .active, some token => some token
      | _, _ => none

/-- Look up the active entry bound to a stateless-reset token. Retired entries (even though
they retain their issued token value as history) and tokens not bound to any active entry
resolve to `none`. If several active entries carry the same token, the earliest issued match is
returned. -/
def lookupResetToken (m : ConnectionIds) (token : Bytes) : Option ConnectionIdEntry :=
  lookupResetTokenList m.entries token

end ConnectionIds

end Quic
