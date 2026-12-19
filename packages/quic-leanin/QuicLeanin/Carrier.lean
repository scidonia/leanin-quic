import QuicLeanin.Loop

/-!
# Public carrier entry points

`Client.start` opens one owner-pinned UDP endpoint and drives a single QUIC connection over it on
the calling LeanIn owner lane. `Client.startWithEndpoint` drives the same connection over an
injected `Endpoint` seam for deterministic in-memory checks.

`Server.start` opens one owner-pinned UDP endpoint and drives a demultiplexed set of server
connections on the calling owner lane; `Server.startWithEndpoint` drives the same server over an
injected `Endpoint` seam.
-/

namespace QuicLeanin

namespace Client

/-- Open a pinned client endpoint at `config.bindAddr` and start a single-connection client carrier
on the calling owner lane. -/
def start {S : Type} (config : ClientConfig S) :
    LeanIn.Task.EAsync CarrierError ConnectionHandle :=
  startClientCarrier config none

/-- Start a single-connection client carrier over a caller-supplied endpoint seam. -/
def startWithEndpoint {S : Type} (config : ClientConfig S) (endpoint : Endpoint) :
    LeanIn.Task.EAsync CarrierError ConnectionHandle :=
  startClientCarrier config (some endpoint)

end Client

namespace Server

/-- Open a pinned client endpoint at `config.bindAddr` and start a server carrier on the calling
owner lane. -/
def start {S : Type} (config : ServerConfig S) :
    LeanIn.Task.EAsync CarrierError ServerHandle :=
  startServerCarrier config none

/-- Start a server carrier over a caller-supplied endpoint seam. -/
def startWithEndpoint {S : Type} (config : ServerConfig S) (endpoint : Endpoint) :
    LeanIn.Task.EAsync CarrierError ServerHandle :=
  startServerCarrier config (some endpoint)

end Server

end QuicLeanin
