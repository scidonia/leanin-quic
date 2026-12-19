import Quic.Connection.Engine.Types

/-!
# Connection-engine connection-ID handling

Local connection-ID issue and retirement events delegate to `Quic.ConnectionIds` and return its
typed `ConnectionIdError` through `ConnectionError.connectionId` without mutating state on
refusal.

Peer `NEW_CONNECTION_ID` frames are validated for sequence/`retire_prior_to` consistency,
connection-ID and token length, duplicate sequences with conflicting values, duplicate
connection-ID bytes or stateless-reset tokens across entries, and the local
`active_connection_id_limit`, which bounds only the active peer connection-ID set. Accepted
frames retire entries whose sequence is below `retire_prior_to`, append the new active entry,
and advance `activeDcid` to the lowest active peer entry when the current destination connection
ID is no longer active and the peer table offers another active connection ID. Peer
`RETIRE_CONNECTION_ID` frames retire the named local connection ID through
`ConnectionIds.retire`.

Locally issued connection IDs are bounded by the peer's negotiated
`active_connection_id_limit` instead: the local manager starts at the RFC 9000 §18.2 default 2
and adopts the peer's validated advertised value (fallback 2) when peer transport parameters are
accepted. Lowering the limit assigns it exactly without retiring existing local entries; new
issuance is refused while the active count has reached the limit.
-/

namespace Quic
namespace Connection
namespace Engine

/-- The local endpoint's limit on active peer connection IDs, from its
`active_connection_id_limit` transport parameter (RFC 9000 §18.2 default 2). -/
def peerActiveConnectionIdLimit (config : Config) : Nat :=
  match config.localTransportParameters.activeConnectionIdLimit with
  | some v => v.value
  | none => 2

/-- The peer's advertised active connection-ID limit from validated peer transport parameters,
falling back to the RFC 9000 §18.2 default 2 when the parameter is absent. -/
def peerAdvertisedActiveConnectionIdLimit (peerTp : TransportParameters) : Nat :=
  match peerTp.activeConnectionIdLimit with
  | some v => v.value
  | none => 2

/-- Set the local connection-ID manager's active limit to the peer's advertised
`active_connection_id_limit`. Assigns the limit exactly even when it is below the current active
count; existing entries are neither retired nor deleted, and new issuance refuses while the
active count has reached the limit. -/
def applyPeerActiveConnectionIdLimit {S : Type} (state : State S)
    (peerTp : TransportParameters) : State S :=
  { state with
      localConnectionIds :=
        { state.localConnectionIds with
            activeLimit := peerAdvertisedActiveConnectionIdLimit peerTp } }

/-- The active peer entry with the lowest sequence number, or `none` when no peer entry is
active. -/
def lowestActivePeerEntry : List ConnectionIdEntry → Option ConnectionIdEntry
  | [] => none
  | e :: rest =>
      if e.status != .active then
        lowestActivePeerEntry rest
      else
        match lowestActivePeerEntry rest with
        | none => some e
        | some b => some (if e.sequence ≤ b.sequence then e else b)

/-- Destination connection ID after a peer-table update: keep the current one while it matches
an active peer entry, otherwise adopt the lowest-sequence active peer entry, or keep the current
value when the peer table has no active entry. -/
def activeDcidAfterPeerTable (entries : List ConnectionIdEntry) (current : Bytes) : Bytes :=
  if entries.any (fun e => e.status == .active && e.connectionId == current) then
    current
  else
    match lowestActivePeerEntry entries with
    | some e => e.connectionId
    | none => current

/-- Issue a local connection ID from caller-supplied bytes and optional reset token through the
local `ConnectionIds` manager. -/
def applyIssueConnectionId {S : Type} (state : State S) (cid : Bytes)
    (token : Option Bytes) : Except ConnectionError (State S) :=
  match ConnectionIds.issue state.localConnectionIds cid token with
  | .error e => .error (.connectionId e)
  | .ok (_, ids) => .ok { state with localConnectionIds := ids }

/-- Retire a local connection ID sequence through the local `ConnectionIds` manager. -/
def applyRetireConnectionId {S : Type} (state : State S) (sequence : Nat) :
    Except ConnectionError (State S) :=
  match ConnectionIds.retire state.localConnectionIds sequence with
  | .error e => .error (.connectionId e)
  | .ok ids => .ok { state with localConnectionIds := ids }

/-- Apply a received peer `NEW_CONNECTION_ID` frame. A frame whose sequence, connection ID,
and reset token match an existing entry is ignored; conflicting duplicates, duplicate
connection IDs or reset tokens, an over-limit active set, and `retire_prior_to` above the frame's
sequence number are refused with typed errors and leave the state unchanged. -/
def applyNewConnectionIdFrame {S : Type} (state : State S) (sequence retirePriorTo : Nat)
    (cid token : Bytes) : Except ConnectionError (State S) :=
  if retirePriorTo > sequence then
    .error .invalidState
  else if cid.length = 0 || cid.length > 20 then
    .error (.connectionId .invalidCidLength)
  else if token.length ≠ 16 then
    .error (.connectionId .invalidTokenLength)
  else
    match state.peerConnectionIds.find? (fun e => e.sequence = sequence) with
    | some existing =>
        if existing.connectionId = cid && existing.statelessResetToken = some token then
          .ok state
        else if existing.connectionId ≠ cid then
          .error (.connectionId .duplicateConnectionId)
        else
          .error (.connectionId .duplicateStatelessResetToken)
    | none =>
        if state.peerConnectionIds.any (fun e => e.connectionId = cid) then
          .error (.connectionId .duplicateConnectionId)
        else if state.peerConnectionIds.any
            (fun e => e.statelessResetToken == some token) then
          .error (.connectionId .duplicateStatelessResetToken)
        else
          let retired :=
            state.peerConnectionIds.map (fun e =>
              if e.sequence < retirePriorTo then { e with status := .retired } else e)
          let entry : ConnectionIdEntry :=
            { sequence := sequence
              connectionId := cid
              statelessResetToken := some token
              status := .active }
          let entries := retired ++ [entry]
          let activeCount := (entries.filter (fun e => e.status == .active)).length
          if peerActiveConnectionIdLimit state.config < activeCount then
            .error (.connectionId .activeLimitExceeded)
          else
            .ok
              { state with
                  peerConnectionIds := entries
                  activeDcid := activeDcidAfterPeerTable entries state.activeDcid }

/-- Apply a received peer `RETIRE_CONNECTION_ID` frame by retiring the named local connection
ID. -/
def applyRetireConnectionIdFrame {S : Type} (state : State S) (sequence : Nat) :
    Except ConnectionError (State S) :=
  applyRetireConnectionId state sequence

end Engine
end Connection
end Quic
