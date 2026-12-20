import LeanIn
import LeanIn.Net.Udp

/-!
# Injectable datagram endpoint seam

`Endpoint` is the carrier's view of one bound datagram socket: send one datagram to a target, park
one controlled receive with optional deadline and stop handle, close the handle, and read the bound
local address. `Endpoint.pinnedClient` adapts a LeanIn `Udp.PinnedClient`; all operations preserve
LeanIn's typed `LeanIn.Net.Error` and its owner-lane rule.
-/

namespace LeaninQuic

/-- Datagram endpoint operations matching the pinned LeanIn UDP client surface. -/
structure Endpoint where
  /-- Send one datagram payload to `target`. -/
  sendTo : ByteArray → Std.Net.SocketAddress →
    LeanIn.Task.EAsync LeanIn.Net.Error Unit
  /-- Park one controlled receive on the supplied clock with per-call controls. -/
  recvFromWith? : LeanIn.Runtime.Clock → LeanIn.Net.Udp.RecvFromControls →
    LeanIn.Task.EAsync LeanIn.Net.Error LeanIn.Net.Udp.RecvFrom
  /-- Close the underlying datagram handle. -/
  close : LeanIn.Task.EAsync LeanIn.Net.Error Unit
  /-- Read the bound local address. -/
  localAddr : IO Std.Net.SocketAddress

namespace Endpoint

/-- Adapt a LeanIn owner-pinned UDP client to the carrier's endpoint seam. -/
def pinnedClient (client : LeanIn.Net.Udp.PinnedClient) : Endpoint where
  sendTo := fun payload target =>
    LeanIn.Net.Udp.PinnedClient.sendTo client payload target
  recvFromWith? := fun clock controls =>
    LeanIn.Net.Udp.PinnedClient.recvFromWith? client clock controls
  close := LeanIn.Net.Udp.PinnedClient.close client
  localAddr := LeanIn.Net.Udp.PinnedClient.localAddr client

end Endpoint

end LeaninQuic
