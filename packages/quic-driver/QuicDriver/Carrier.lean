import QuicDriver.Loop
import QuicDriver.Turn

/-!
# Public driver entry points

`Client.start` opens one owner-pinned UDP endpoint and drives a single QUIC connection over it on
the calling LeanIn owner lane. `Server.start` opens one owner-pinned UDP endpoint and drives a
demultiplexed set of server connections on the calling owner lane.
-/

namespace QuicDriver

namespace Client

/-- Open a pinned client endpoint at `config.bindAddr` and start a single-connection driver on
the calling owner lane. -/
def start (config : ClientConfig) : LeanIn.Task.EAsync DriverError ConnectionHandle :=
  startClientCarrier config

/-- Open a pinned client endpoint at `config.bindAddr` and start a single-connection owner-lane
session with the given turn hook, per-turn bounds, and optional strict owner wake. -/
def startWithOptions (config : ClientConfig) (options : SessionOptions) :
    LeanIn.Task.EAsync DriverError ConnectionHandle :=
  startClientCarrierWithOptions config options

end Client

namespace Server

/-- Open a pinned server endpoint at `config.bindAddr` and start a server driver on the calling
owner lane. -/
def start (config : ServerConfig) : LeanIn.Task.EAsync DriverError ServerHandle :=
  startServerCarrier config

end Server

end QuicDriver
