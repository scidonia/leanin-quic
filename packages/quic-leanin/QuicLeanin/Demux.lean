import Quic.Connection.Engine
import QuicLeanin.Driver
import QuicLeanin.Types

/-!
# Server datagram demultiplexing

Pure destination-connection-ID extraction and routing for a server carrier endpoint. Long-header
datagrams use the pure engine's protected-long-header parser (version 1); short-header datagrams
are matched against the active local connection IDs of the candidate connections. A version-1
Initial whose destination connection ID is not registered yields a new-connection decision;
unknown routes, unsupported versions, and malformed datagrams are dropped without touching any
connection state.

`connectionConfigForInitial` derives a per-connection server engine configuration from a configured
server template, the client's Initial destination connection ID, and a minted local connection ID,
updating the advertised `initial_source_connection_id` and `original_destination_connection_id`
transport parameters to match.
-/

namespace QuicLeanin

open Quic
open Quic.Connection.Engine

/-- Reason a received datagram is dropped before reaching any connection. -/
inductive DemuxDrop where
  | malformed
  | unsupportedVersion
  | unknownRoute
  deriving Repr, DecidableEq, BEq

/-- One active local connection-ID route entry: the connection's position in the routing table and
the active local connection ID bytes registered for it. -/
structure LocalCid where
  connectionIndex : Nat
  connectionId : Bytes
  deriving Repr, DecidableEq, BEq

/-- Routing decision for one datagram. `existing` names a zero-based position in the supplied
routing table; `newConnection` carries the Initial header's destination and source connection IDs;
`drop` touches no connection. -/
inductive DatagramRoute where
  | existing (connectionIndex : Nat)
  | newConnection (dcid : Bytes) (scid : Bytes)
  | drop (reason : DemuxDrop)
  deriving Repr, DecidableEq, BEq

/-- Active local connection IDs registered in one connection's engine state. Retired entries are
excluded. -/
def activeLocalCids {S : Type} (state : State S) : List Bytes :=
  (Quic.ConnectionIds.activeEntries state.localConnectionIds).map
    (fun entry => entry.connectionId)

/-- Routing-table entries for one connection at position `connectionIndex`, derived from the
active local connection IDs in its engine state. -/
def routeEntries {S : Type} (connectionIndex : Nat) (state : State S) : List LocalCid :=
  (activeLocalCids state).map
    (fun cid => { connectionIndex := connectionIndex, connectionId := cid })

private def findExactCid (cid : Bytes) (entries : List LocalCid) : Option LocalCid :=
  entries.find? (fun entry => entry.connectionId == cid)

private def findPrefixCid (rest : Bytes) (entries : List LocalCid) : Option LocalCid :=
  entries.foldl
    (fun best entry =>
      if cidMatchesPrefix entry.connectionId rest then
        match best with
        | none => some entry
        | some current =>
            if entry.connectionId.length > current.connectionId.length then
              some entry
            else
              some current
      else best)
    none

/-- Decide how a received datagram routes against the active local connection IDs in `entries`.
Long headers are parsed with the engine's version-1 protected-long-header parser; a version-1
Initial with no registered destination connection ID requests a new connection. Short headers
match the longest active local connection-ID prefix. Unknown routes, unsupported versions,
malformed headers, and unsupported long-header packet types are dropped. -/
def resolveRoute (datagram : Bytes) (entries : List LocalCid) : DatagramRoute :=
  match datagram with
  | [] => .drop .malformed
  | b0 :: _ =>
      if (b0.toNat / 128) % 2 == 1 then
        match parseProtectedLong datagram with
        | .error .unsupportedVersion => .drop .unsupportedVersion
        | .error _ => .drop .malformed
        | .ok header =>
            let typeBits := (b0.toNat / 16) % 4
            if typeBits != 0 && typeBits != 2 then
              .drop .malformed
            else
              match findExactCid header.dcid entries with
              | some entry => .existing entry.connectionIndex
              | none =>
                  match header.headerType with
                  | .initial => .newConnection header.dcid header.scid
                  | _ => .drop .unknownRoute
      else
        if (b0.toNat / 64) % 2 != 1 then
          .drop .malformed
        else
          match findPrefixCid (datagram.drop 1) entries with
          | some entry => .existing entry.connectionIndex
          | none => .drop .unknownRoute

/-- Derive one server connection's engine configuration from the configured server template, the
client Initial's destination connection ID (`initialDcid`), and the minted local connection ID
(`localCid`). The Initial keys use the client's destination connection ID, the server's active
destination connection ID starts as that ID until the client Initial supplies the peer's source
connection ID, and the advertised transport parameters name the minted local CID and the client's
original destination connection ID. -/
def connectionConfigForInitial (template : Config)
    (initialDcid localCid : Bytes) : Config :=
  { template with
      initialDcid := initialDcid
      originalDcid := initialDcid
      localInitialScid := localCid
      localTransportParameters :=
        { template.localTransportParameters with
            initialSourceConnectionId := some localCid
            originalDestinationConnectionId := some initialDcid } }

end QuicLeanin
