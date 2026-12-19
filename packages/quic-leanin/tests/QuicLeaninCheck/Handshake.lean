import Quic
import QuicLeaninCheck.Check

/-!
# Deterministic two-sided fake handshake seam

A pure `Quic.Handshake` implementation whose client and server scripts exchange a fixed
ClientHello, server Initial/Handshake output, and client Handshake output, emitting constant
handshake and application traffic secrets and completion data carrying the peer's encoded
transport parameters. The scripts match the pure engine's phase mapping so a client carrier and a
scripted peer complete a real QUIC handshake over loopback UDP.
-/

namespace QuicLeaninCheck

open Quic

/-- Fixed connection identifiers and application protocol used by the loopback check. -/
def fakeInitialDcid : Bytes := [0x83, 0x94, 0xc8, 0xf0, 0x3e, 0x51, 0x57, 0x08]
def fakeClientScid : Bytes := [0x01, 0x02, 0x03, 0x04]
def fakeServerScid : Bytes := [0x05, 0x06, 0x07, 0x08]
def fakeAlpn : Bytes := [0x68, 0x33]

private def vOf (n : Nat) : Varint :=
  match Varint.ofNat? n with
  | .ok value => value
  | .error _ => ⟨0, by decide⟩

private def tpFor (scid : Bytes) (odcid : Option Bytes) (idleMs : Nat) : TransportParameters :=
  { initialSourceConnectionId := some scid
    originalDestinationConnectionId := odcid
    maxIdleTimeout := some (vOf idleMs)
    initialMaxData := some (vOf 65536)
    initialMaxStreamDataBidiLocal := some (vOf 65536)
    initialMaxStreamDataBidiRemote := some (vOf 65536)
    initialMaxStreamDataUni := some (vOf 65536)
    initialMaxStreamsBidi := some (vOf 4)
    initialMaxStreamsUni := some (vOf 4) }

/-- Transport parameters of the fake client and server peers. -/
def fakeClientTransportParameters : TransportParameters :=
  tpFor fakeClientScid none 3000
def fakeServerTransportParameters : TransportParameters :=
  tpFor fakeServerScid (some fakeInitialDcid) 2000

/-- Configuration of the deterministic two-sided fake handshake. -/
structure FakeHandshakeConfig where
  clientTransportParameters : TransportParameters := fakeClientTransportParameters
  serverTransportParameters : TransportParameters := fakeServerTransportParameters
  clientHello : Bytes := [0x63, 0x68, 0x2d, 0x31]
  serverInitial : Bytes := [0x73, 0x69, 0x01]
  serverHandshake : Bytes := [0x73, 0x68, 0x02]
  clientHandshake : Bytes := [0x63, 0x68, 0x05]
  selectedAlpn : Option Bytes := some fakeAlpn
  deriving Repr, DecidableEq, BEq

def defaultFakeHandshakeConfig : FakeHandshakeConfig := {}

/-- Session state of the deterministic fake handshake. -/
structure FakeHandshakeSession where
  role : HandshakeRole
  stage : Nat := 0
  aborted : Bool := false
  deriving Repr, DecidableEq, BEq

private def secretBytes (n : Nat) : Bytes :=
  List.replicate 32 (UInt8.ofNat n)

private def hsSecretClient : Bytes := secretBytes 0x31
private def hsSecretServer : Bytes := secretBytes 0x32
private def appSecretClient : Bytes := secretBytes 0x33
private def appSecretServer : Bytes := secretBytes 0x34

private def secretEvent (phase : TlsPhase) (direction : Direction) (secret : Bytes) :
    HandshakeEvent :=
  .secret { phase := phase, direction := direction, suite := .aes128GcmSha256, secret := secret }

private def encodeTp? (tp : TransportParameters) : Option Bytes :=
  match encodeTransportParameters tp with
  | .ok bytes => some bytes
  | .error _ => none

private def completeEvent (peerTp : TransportParameters) (alpn : Option Bytes) :
    HandshakeEvent :=
  .complete { peerTransportParameters := encodeTp? peerTp, selectedAlpn := alpn }

/-- Construct the deterministic fake `Quic.Handshake` session for `config`. -/
def fakeHandshake (config : FakeHandshakeConfig) : Quic.Handshake FakeHandshakeSession where
  start := fun handshakeConfig =>
    match handshakeConfig.role with
    | .client =>
        .ok ({ role := .client, stage := 0 },
          [HandshakeEvent.output .plaintext config.clientHello])
    | .server =>
        .ok ({ role := .server, stage := 0 }, [])
  feed := fun state _phase _data =>
    match state.role, state.stage with
    | .client, 0 =>
        .ok ({ state with stage := 1 },
          [ secretEvent .handshake .server hsSecretServer
          , secretEvent .handshake .client hsSecretClient ])
    | .client, 1 =>
        .ok ({ state with stage := 2 },
          [ secretEvent .application .server appSecretServer
          , secretEvent .application .client appSecretClient
          , HandshakeEvent.output .handshake config.clientHandshake
          , completeEvent config.serverTransportParameters config.selectedAlpn ])
    | .server, 0 =>
        .ok ({ state with stage := 1 },
          [ secretEvent .handshake .server hsSecretServer
          , secretEvent .handshake .client hsSecretClient
          , HandshakeEvent.output .plaintext config.serverInitial
          , HandshakeEvent.output .handshake config.serverHandshake ])
    | .server, 1 =>
        .ok ({ state with stage := 2 },
          [ secretEvent .application .server appSecretServer
          , secretEvent .application .client appSecretClient
          , completeEvent config.clientTransportParameters config.selectedAlpn ])
    | _, _ =>
        .ok (state, [])
  drain := fun state => .ok (state, [])
  abort := fun state => .ok ({ state with aborted := true }, [])

/-- The default deterministic fake handshake. -/
def fakeHandshakeDefault : Quic.Handshake FakeHandshakeSession :=
  fakeHandshake defaultFakeHandshakeConfig

private def outputsOf (events : List HandshakeEvent) : List (TlsPhase × Bytes) :=
  HandshakeEvent.outputList events

private def secretsOf (events : List HandshakeEvent) : List TrafficSecret :=
  HandshakeEvent.secretList events

private def completionOf (events : List HandshakeEvent) : Option HandshakeComplete :=
  events.findSome? fun
    | .complete completion => some completion
    | _ => none

private def clientStartShape : Bool :=
  match fakeHandshakeDefault.start
      { role := .client, offeredCipherSuites := [.aes128GcmSha256],
        localTransportParameters := none, alpnProtocols := [fakeAlpn] } with
  | .ok (state, events) =>
      state.role == .client &&
        outputsOf events == [(.plaintext, defaultFakeHandshakeConfig.clientHello)]
  | .error _ => false

private def serverFeedShape : Bool :=
  let start := fakeHandshakeDefault.start
    { role := .server, offeredCipherSuites := [.aes128GcmSha256],
      localTransportParameters := none, alpnProtocols := [fakeAlpn] }
  match start with
  | .error _ => false
  | .ok (state, _) =>
      match fakeHandshakeDefault.feed state .plaintext defaultFakeHandshakeConfig.clientHello with
      | .error _ => false
      | .ok (state', events) =>
          secretsOf events ==
            [ { phase := .handshake, direction := .server, suite := .aes128GcmSha256,
                secret := hsSecretServer },
              { phase := .handshake, direction := .client, suite := .aes128GcmSha256,
                secret := hsSecretClient } ]
            && outputsOf events ==
              [ (.plaintext, defaultFakeHandshakeConfig.serverInitial),
                (.handshake, defaultFakeHandshakeConfig.serverHandshake) ]
            && state'.stage == 1

private def clientCompletionShape : Bool :=
  match fakeHandshakeDefault.start
      { role := .client, offeredCipherSuites := [.aes128GcmSha256],
        localTransportParameters := none, alpnProtocols := [fakeAlpn] } with
  | .error _ => false
  | .ok (state0, _) =>
      match fakeHandshakeDefault.feed state0 .plaintext defaultFakeHandshakeConfig.serverInitial with
      | .error _ => false
      | .ok (state1, _) =>
          match fakeHandshakeDefault.feed state1 .handshake defaultFakeHandshakeConfig.serverHandshake with
          | .error _ => false
          | .ok (_, events) =>
              match completionOf events with
              | some completion =>
                  completion.peerTransportParameters ==
                    encodeTp? fakeServerTransportParameters
                    && completion.selectedAlpn == some fakeAlpn
              | none => false

private def serverCompletionShape : Bool :=
  match fakeHandshakeDefault.start
      { role := .server, offeredCipherSuites := [.aes128GcmSha256],
        localTransportParameters := none, alpnProtocols := [fakeAlpn] } with
  | .error _ => false
  | .ok (state0, _) =>
      match fakeHandshakeDefault.feed state0 .plaintext defaultFakeHandshakeConfig.clientHello with
      | .error _ => false
      | .ok (state1, _) =>
          match fakeHandshakeDefault.feed state1 .handshake defaultFakeHandshakeConfig.clientHandshake with
          | .error _ => false
          | .ok (_, events) =>
              match completionOf events with
              | some completion =>
                  completion.peerTransportParameters ==
                    encodeTp? fakeClientTransportParameters
                    && completion.selectedAlpn == some fakeAlpn
              | none => false

def handshakeGroups : List CheckGroup :=
  [ { name := "fake-handshake"
      cases :=
        [ checkBool "client start emits ClientHello at plaintext" clientStartShape,
          checkBool "server first feed emits secrets and Initial/Handshake output" serverFeedShape,
          checkBool "client completes with server transport parameters" clientCompletionShape,
          checkBool "server completes with client transport parameters" serverCompletionShape ] } ]

end QuicLeaninCheck
