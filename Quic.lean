import Quic.Error
import Quic.Varint
import Quic.PacketNumber
import Quic.Stream.Id
import Quic.Stream.Send
import Quic.Stream.Receive
import Quic.Stream.Flow
import Quic.Packet
import Quic.Frame
import Quic.TransportParams
import Quic.Crypto
import Quic.Keys
import Quic.Protection
import Quic.Connection.Ids
import Quic.Connection.Params
import Quic.Connection.Engine
import Quic.Ack
import Quic.Recovery
import Quic.Proof.Varint
import Quic.Proof.PacketNumber
import Quic.Proof.Crypto
import Quic.Proof.Keys
import Quic.Proof.Protection
import Quic.Proof.StreamId
import Quic.Proof.StreamSend
import Quic.Proof.StreamReceive
import Quic.Proof.StreamFlow
import Quic.Proof.Packet
import Quic.Proof.Frame
import Quic.Proof.TransportParams
import Quic.Stream.Data
import Quic.Proof.StreamData

import Quic.Handshake
import Quic.Proof.Handshake

import Quic.Tls
import Quic.Proof.Tls

import Quic.Proof.ConnectionIds
import Quic.Proof.ConnectionParams

import Quic.Proof.Ack
import Quic.Proof.Recovery
import Quic.Proof.ConnectionEngine

/-!
# `Quic`

The root module of the pure QUIC package. It imports the core types, the wire codecs and their
proofs, the RFC 9001 TLS binding, connection and stream foundations, the recovery core, the pure
connection engine (`Quic.Connection.Engine`), and the connection-engine proof modules. The pure
core imports no `LeanIn` and no `Std.Async`, opens no socket, and reads no clock; the LeanIn
carrier is planned as a separate package under `packages/`.
-/

