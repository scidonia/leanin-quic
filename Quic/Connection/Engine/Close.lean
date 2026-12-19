import Quic.Connection.Engine.Types

/-!
# Connection close, idle timeout, and anti-amplification helpers

This module holds the engine's idle-timeout negotiation, close-frame selection and recording,
anti-amplification budget checks, and transient-state clearing shared by the handshake, packet,
and step modules. A connection's idle timeout is the minimum of the present non-zero
`max_idle_timeout` values from the local and peer transport parameters, in milliseconds
converted to nanoseconds; an absent or zero value contributes no timeout, and with neither side
supplying a non-zero value the idle timer is disabled.

Local close selects the highest packet-number space with usable send keys (application, then
handshake, then Initial) for a transport close, and only the application space for an
application close. Closing a connection clears pending CRYPTO, stream, read-credit,
retransmission, and withheld-send work; a closed connection has no armed timers and holds no
withheld or retransmittable sends.
-/

namespace Quic
namespace Connection
namespace Engine

/-- Drain timeout used for a locally closed connection before it becomes fully closed. -/
def closingDrainTimeoutNs : Time := 3 * 1_000_000_000

/-- Non-zero `max_idle_timeout` in milliseconds, or `none` when absent or zero. -/
def maxIdleTimeoutMs (tp : TransportParameters) : Option Nat :=
  match tp.maxIdleTimeout with
  | some v => if v.value = 0 then none else some v.value
  | none => none

/-- Negotiated idle timeout in nanoseconds: the minimum of the present non-zero local and peer
`max_idle_timeout` values, or `none` when neither supplies one. -/
def negotiatedIdleTimeoutNs (localTp : TransportParameters)
    (peerTp : Option TransportParameters) : Option Time :=
  let localMs := maxIdleTimeoutMs localTp
  let peerMs :=
    match peerTp with
    | none => none
    | some tp => maxIdleTimeoutMs tp
  match localMs, peerMs with
  | none, none => none
  | some a, none => some (a * 1_000_000)
  | none, some b => some (b * 1_000_000)
  | some a, some b => some (min a b * 1_000_000)

/-- Convert a natural number into a varint when it fits below `2^62`. -/
def natVarint? (n : Nat) : Option Varint :=
  match Varint.ofNat? n with
  | .ok v => some v
  | .error _ => none

/-- Transport connection-close frame (`0x1c`) with a zero offending frame type. -/
def transportCloseFrame (code : Nat) (reason : Bytes) : Option Frame :=
  match natVarint? code with
  | some c => some (.connectionClose c zeroVarint reason)
  | none => none

/-- Application connection-close frame (`0x1d`). -/
def applicationCloseFrame (code : Nat) (reason : Bytes) : Option Frame :=
  match natVarint? code with
  | some c => some (.connectionCloseApp c reason)
  | none => none

/-- Close information recorded for a locally requested close. -/
def localCloseInfo (code : Nat) (reason : Bytes) : CloseInfo :=
  { errorCode := code
    frameType := none
    reason := reason
    source := .local }

/-- Close information recorded for an idle timeout (NO_ERROR, no reason bytes). -/
def idleCloseInfo : CloseInfo :=
  { errorCode := 0
    frameType := none
    reason := []
    source := .idleTimeout }

/-- Close information for a received peer close frame, or `none` for any other frame. -/
def peerCloseInfoFromFrame : Frame → Option CloseInfo
  | .connectionClose errorCode frameType reason =>
      some
        { errorCode := errorCode.value
          frameType := some frameType.value
          reason := reason
          source := .peer }
  | .connectionCloseApp errorCode reason =>
      some
        { errorCode := errorCode.value
          frameType := none
          reason := reason
          source := .peer }
  | _ => none

/-- Whether the server anti-amplification limit permits a datagram of `datagramLen` bytes. -/
def antiAmplificationAllows {S : Type} (st : State S) (datagramLen : Nat) : Bool :=
  st.peerAddressValidated || decide (st.bytesSent + datagramLen ≤ 3 * st.bytesReceived)

namespace State

/-- The idle timeout this connection would use with its currently known transport parameters. -/
def negotiatedIdleTimeoutNs {S : Type} (st : State S) : Option Time :=
  Quic.Connection.Engine.negotiatedIdleTimeoutNs
    st.config.localTransportParameters st.peerTransportParameters

/-- Record activity at explicit time `now`, restarting the idle deadline when a timeout is
negotiated. -/
def touchActivity {S : Type} (st : State S) (now : Time) : State S :=
  { st with
      lastActivity := now
      idleDeadline := (negotiatedIdleTimeoutNs st).map (fun ns => now + ns) }

/-- Recompute the idle deadline from the last activity time after the negotiated timeout
changes (for example when peer transport parameters arrive). -/
def refreshIdleDeadline {S : Type} (st : State S) : State S :=
  { st with
      idleDeadline := (negotiatedIdleTimeoutNs st).map (fun ns => st.lastActivity + ns) }

/-- Whether the open connection's idle deadline has elapsed at explicit time `now`. -/
def idleExpired {S : Type} (st : State S) (now : Time) : Bool :=
  match st.idleDeadline with
  | some deadline => decide (deadline ≤ now)
  | none => false

/-- Whether `space` has usable send keys for a close frame. -/
def closeSpaceUsable {S : Type} (st : State S) (space : PacketNumberSpace) : Bool :=
  let sp := st.packetSpace space
  let lk := st.keys.get space.sendLevel
  !sp.discarded && !lk.discarded && lk.send.isSome

/-- Highest packet-number space with usable send keys for a transport close. -/
def transportCloseSpace {S : Type} (st : State S) : Option PacketNumberSpace :=
  if closeSpaceUsable st .application then some .application
  else if closeSpaceUsable st .handshake then some .handshake
  else if closeSpaceUsable st .initial then some .initial
  else none

/-- Application-space send keys for an application close (1-RTT only). -/
def applicationCloseSpace {S : Type} (st : State S) : Option PacketNumberSpace :=
  if closeSpaceUsable st .application then some .application else none

/-- Clear queued CRYPTO output, pending stream actions, queued read-credit frames, withheld
sends, and retransmission queues across all packet-number spaces. -/
def clearTransient {S : Type} (st : State S) : State S :=
  let clearSpace (sp : PacketSpace) : PacketSpace := { sp with retransmitFrames := [] }
  { st with
      pendingCrypto := []
      pendingStreamActions := []
      pendingCreditFrames := []
      heldSends := []
      initialSpace := clearSpace st.initialSpace
      handshakeSpace := clearSpace st.handshakeSpace
      applicationSpace := clearSpace st.applicationSpace }

/-- Transition to the terminal closed state with recorded close information and no pending
work, idle timer, closing deadline, or retransmittable close frame. -/
def enterClosed {S : Type} (st : State S) (info : CloseInfo) : State S :=
  let base := clearTransient st
  { base with
      status := .closed
      closeInfo := some info
      idleDeadline := none
      closingDeadline := none
      closeFrame := none
      closePacketSpace := none }

end State

end Engine
end Connection
end Quic
