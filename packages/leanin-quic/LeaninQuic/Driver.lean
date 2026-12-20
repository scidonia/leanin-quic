import Quic.Connection.Engine
import Std

/-!
# Pure carrier driver over the connection engine

`DriverState` pairs one pure `Quic.Connection.Engine.State S` with the connection's peer address
and its current engine deadline. `Driver.create` and `Driver.step` delegate to the engine and
return the engine's actions in emission order as `Effects`; this module performs no IO, reads no
clock, and touches no socket. The owner-lane loop executes the effects.
-/

namespace LeaninQuic

/-- Carrier-side state for one connection: the pure engine state, the peer endpoint datagrams are
sent to, and the earliest deadline reported by the engine. -/
structure DriverState (S : Type) where
  state : Quic.Connection.Engine.State S
  peerAddr : Option Std.Net.SocketAddress := none
  deadline : Option Quic.Time := none

/-- Actions returned by one engine transition, in engine emission order. -/
structure Effects where
  actions : List Quic.Connection.Engine.Action := []
  deriving Repr, DecidableEq, BEq

namespace Effects

/-- The datagrams to send, in emission order. -/
def datagrams (effects : Effects) : List Quic.Bytes :=
  effects.actions.filterMap fun
    | .sendDatagram bytes => some bytes
    | _ => none

/-- The stream-accepted notifications in emission order. -/
def streamAccepted (effects : Effects) : List Quic.StreamId :=
  effects.actions.filterMap fun
    | .streamAccepted sid => some sid
    | _ => none

/-- The stream-data notifications in emission order. -/
def streamData (effects : Effects) : List (Quic.StreamId × Quic.Bytes × Bool) :=
  effects.actions.filterMap fun
    | .streamData sid data fin => some (sid, data, fin)
    | _ => none

/-- The stream-reset notifications in emission order. -/
def streamResets (effects : Effects) : List (Quic.StreamId × Quic.Varint) :=
  effects.actions.filterMap fun
    | .streamReset sid code => some (sid, code)
    | _ => none

/-- The stop-sending notifications in emission order. -/
def streamStops (effects : Effects) : List (Quic.StreamId × Quic.Varint) :=
  effects.actions.filterMap fun
    | .streamStopped sid code => some (sid, code)
    | _ => none

/-- The connection-close notification, when the engine emitted one. -/
def connectionClosed (effects : Effects) : Option Quic.Connection.Engine.CloseInfo :=
  effects.actions.findSome? fun
    | .connectionClosed info => some info
    | _ => none

/-- The last armed timer deadline reported in the action list, when present. -/
def armTimerDeadline (effects : Effects) : Option Quic.Time :=
  effects.actions.foldl
    (fun acc action =>
      match action with
      | .armTimer deadline => some deadline
      | _ => acc)
    none

end Effects

/-- Construct the driver for a connection from the engine configuration and injected seams.
The engine's initial actions (a client's Initial flight) are returned as effects for the loop to
execute. -/
def Driver.create {S : Type} (config : Quic.Connection.Engine.Config)
    (crypto : Quic.CryptoPrimitives) (handshake : Quic.Handshake S)
    (peerAddr : Option Std.Net.SocketAddress := none) :
    Except Quic.ConnectionError (DriverState S × Effects) :=
  match Quic.Connection.Engine.create config crypto handshake with
  | .error error => .error error
  | .ok (state, actions) =>
      let effects : Effects := { actions := actions }
      let deadline :=
        match effects.armTimerDeadline with
        | some armed => some armed
        | none => state.nextDeadline
      .ok ({ state := state, peerAddr := peerAddr, deadline := deadline }, effects)

/-- Advance one connection by one engine event at explicit time `now`, returning the new driver
state and the engine's actions in emission order. A refusal leaves the caller's state unchanged
and carries the engine's typed error. -/
def Driver.step {S : Type} (crypto : Quic.CryptoPrimitives)
    (handshake : Quic.Handshake S) (now : Quic.Time)
    (driver : DriverState S) (event : Quic.Connection.Engine.Event) :
    Except Quic.ConnectionError (DriverState S × Effects) :=
  match Quic.Connection.Engine.step crypto handshake now driver.state event with
  | .error error => .error error
  | .ok (state, actions) =>
      let effects : Effects := { actions := actions }
      let deadline :=
        match effects.armTimerDeadline with
        | some armed => some armed
        | none => state.nextDeadline
      .ok ({ driver with state := state, deadline := deadline }, effects)

end LeaninQuic
