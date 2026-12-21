import QuicDriverCheck
import QuicDriverCheck.Contracts.Handshake
import QuicDriverCheck.Contracts.IdleTimeout
import QuicDriverCheck.Contracts.Close
import QuicDriverCheck.Contracts.Streams
import QuicDriverCheck.Contracts.FlowControl
import QuicDriverCheck.Contracts.ResetStop
import QuicDriverCheck.Contracts.ServerIsolation
import QuicDriverCheck.Contracts.Refusals
import QuicDriverCheck.Contracts.ServerClose
import QuicDriverCheck.Contracts.Retry
import QuicDriverCheck.Contracts.Turn
import QuicDriverCheck.Contracts.Session
import QuicDriverCheck.Contracts.Owner
import QuicDriverCheck.Contracts.OwnershipBase
import QuicDriverCheck.Contracts.OwnershipSurface
import QuicDriverCheck.Contracts.StreamCause
import QuicDriverCheck.Contracts.StreamCancelable
import QuicDriverCheck.Contracts.StreamCancel2
import QuicDriverCheck.Contracts.StreamCancel5
import QuicDriverCheck.Contracts.StreamCancel6
import QuicDriverCheck.Contracts.StreamAdmission
import QuicDriverCheck.Contracts.StreamBackpressure
import QuicDriverCheck.Contracts.StreamViews
import QuicDriverCheck.Contracts.StreamAdmissionOrder
import QuicDriverCheck.Contracts.ErrorSurface
import QuicDriverCheck.Contracts.MachinePinned
import QuicDriverCheck.Contracts.LiveApi
import QuicDriverCheck.Contracts.LiveTurn
import QuicDriverCheck.Contracts.LiveOps
import QuicDriverCheck.Contracts.Lane
import QuicDriverCheck.Contracts.TerminalSemantics
import QuicDriverCheck.Contracts.BytePath
import QuicDriverCheck.Contracts.ByteRead
import QuicDriverCheck.Contracts.ByteOutput

/-!
# Public-API behavior groups

`Contracts.groups` collects the loopback connection-driver behavior groups in order.
-/

namespace QuicDriverCheck
namespace Contracts

open QuicDriverCheck

def ownbaseGroup : CheckGroup :=
  { OwnershipBase.group with
      ioCases := OwnershipBase.group.ioCases ++ OwnershipSurface.ioCases }

def cancelableGroup : CheckGroup :=
  { StreamCancel2.group with
      ioCases := StreamCancel2.group.ioCases ++ StreamCancel5.ioCases ++
        StreamCancel6.ioCases }

def groups : List CheckGroup :=
  [ Handshake.group, IdleTimeout.group, Close.group, Streams.group, FlowControl.group,
    ResetStop.group, ServerIsolation.group, Refusals.group, ServerClose.group, Retry.group,
    Turn.group, Session.group, Owner.group, ownbaseGroup, StreamCause.group,
    StreamCancelable.group, StreamAdmission.group, StreamBackpressure.group,
    StreamViews.group, StreamAdmissionOrder.group, ErrorSurface.group,
    MachinePinned.group, LiveApi.group, LiveTurn.group, LiveOps.group, Lane.group,
    TerminalSemantics.group, BytePath.group, ByteRead.group, ByteOutput.group,
    cancelableGroup ]

end Contracts
end QuicDriverCheck
