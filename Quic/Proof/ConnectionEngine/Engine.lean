import Quic.Connection.Engine
import Quic.Connection.Engine.Step
import Quic.Connection.Engine.Close
import Quic.Proof.ConnectionEngine.Streams
import Quic.Proof.ConnectionEngine.Recovery

/-!
# Connection-engine step invariants

Theorems for `step`: anti-amplification preservation, idle-timeout closing, and silence in the
terminal closed state.
-/

open Quic

namespace Quic
namespace Connection
namespace Engine

private def AntiAmp {S : Type} (st : State S) : Prop :=
  st.peerAddressValidated = true ∨ st.bytesSent ≤ 3 * st.bytesReceived

private theorem touchActivity_antiAmp {S : Type} (st : State S) (now : Time)
    (h : AntiAmp st) : AntiAmp (State.touchActivity st now) := by
  simpa [AntiAmp, State.touchActivity] using h

private theorem refreshIdleDeadline_antiAmp {S : Type} (st : State S)
    (h : AntiAmp st) : AntiAmp (State.refreshIdleDeadline st) := by
  simpa [AntiAmp, State.refreshIdleDeadline] using h

private theorem markPeerAddressValidated_antiAmp {S : Type} (st : State S)
    (h : AntiAmp st) : AntiAmp (markPeerAddressValidated st) := by
  simpa [AntiAmp, markPeerAddressValidated] using h

private theorem refreshRecoveryForPeerParams_antiAmp {S : Type} (st : State S)
    (h : AntiAmp st) : AntiAmp (refreshRecoveryForPeerParams st) := by
  unfold refreshRecoveryForPeerParams
  split <;> simpa [AntiAmp] using h

private theorem clearTransient_antiAmp {S : Type} (st : State S)
    (h : AntiAmp st) : AntiAmp (State.clearTransient st) := by
  simp [AntiAmp, State.clearTransient] at h ⊢; exact h

private theorem enterClosed_antiAmp {S : Type} (st : State S) (info : CloseInfo)
    (h : AntiAmp st) : AntiAmp (State.enterClosed st info) := by
  simp [AntiAmp, State.enterClosed, State.clearTransient] at h ⊢; exact h

private theorem installInstalledKey_antiAmp {S : Type} (st : State S) (installed : InstalledKeys)
    (h : AntiAmp st) : AntiAmp (installInstalledKey st installed) := by
  simpa [AntiAmp, installInstalledKey] using h

private theorem installInstalledKeys_antiAmp {S : Type} (st : State S) (keys : List InstalledKeys)
    (h : AntiAmp st) : AntiAmp (installInstalledKeys st keys) := by
  unfold installInstalledKeys
  induction keys generalizing st with
  | nil => simpa using h
  | cons k ks ih =>
      simp only [List.foldl_cons]
      exact ih (installInstalledKey st k) (installInstalledKey_antiAmp st k h)

private theorem enqueueCryptoWrites_antiAmp {S : Type} (st : State S) (writes : List CryptoWrite)
    (h : AntiAmp st) : AntiAmp (enqueueCryptoWrites st writes) := by
  simp [AntiAmp, enqueueCryptoWrites] at h ⊢; exact h

private theorem applyPeerActiveConnectionIdLimit_antiAmp {S : Type} (st : State S)
    (tp : TransportParameters) (h : AntiAmp st) :
    AntiAmp (applyPeerActiveConnectionIdLimit st tp) := by
  simpa [AntiAmp, applyPeerActiveConnectionIdLimit] using h

private theorem abortHandshakeSession_antiAmp {S : Type} (handshake : Handshake S)
    (st st' : State S)
    (h : abortHandshakeSession handshake st = .ok st') (hA : AntiAmp st) :
    AntiAmp st' := by
  unfold abortHandshakeSession at h
  cases hs : st.session with
  | none =>
      simp [hs] at h
      subst st'
      exact hA
  | some s =>
      simp only [hs] at h
      cases hab : handshake.abort s with
      | error e => simp [hab] at h
      | ok p =>
          simp only [hab, Except.ok.injEq] at h
          subst st'
          simpa [AntiAmp] using hA

private theorem applyHandshakeDone_antiAmp {S : Type} (st st' : State S)
    (h : applyHandshakeDone st = .ok st') (hA : AntiAmp st) : AntiAmp st' := by
  unfold applyHandshakeDone at h
  split at h
  · simp at h
  · simp only [Except.ok.injEq] at h
    subst st'
    simpa [AntiAmp] using hA

private theorem applyIssueConnectionId_antiAmp {S : Type} (state st' : State S)
    (cid : Bytes) (token : Option Bytes)
    (h : applyIssueConnectionId state cid token = .ok st') (hA : AntiAmp state) : AntiAmp st' := by
  unfold applyIssueConnectionId at h
  split at h
  · simp at h
  · simp only [Except.ok.injEq] at h
    subst st'
    simpa [AntiAmp] using hA

private theorem applyRetireConnectionId_antiAmp {S : Type} (state st' : State S)
    (sequence : Nat)
    (h : applyRetireConnectionId state sequence = .ok st') (hA : AntiAmp state) : AntiAmp st' := by
  unfold applyRetireConnectionId at h
  split at h
  · simp at h
  · simp only [Except.ok.injEq] at h
    subst st'
    simpa [AntiAmp] using hA

private theorem applyNewConnectionIdFrame_antiAmp {S : Type} (state st' : State S)
    (sequence retirePriorTo : Nat) (cid token : Bytes)
    (h : applyNewConnectionIdFrame state sequence retirePriorTo cid token = .ok st')
    (hA : AntiAmp state) : AntiAmp st' := by
  unfold applyNewConnectionIdFrame at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · split at h
          · simp only [Except.ok.injEq] at h
            subst st'
            exact hA
          · split at h
            · simp at h
            · simp at h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · dsimp only at h
              split at h
              · simp at h
              · simp only [Except.ok.injEq] at h
                subst st'
                simpa [AntiAmp] using hA

private theorem applyRetireConnectionIdFrame_antiAmp {S : Type} (state st' : State S)
    (sequence : Nat)
    (h : applyRetireConnectionIdFrame state sequence = .ok st') (hA : AntiAmp state) :
    AntiAmp st' := by
  exact applyRetireConnectionId_antiAmp state st' sequence h hA


private theorem withPacketSpace_antiAmp {S : Type} (st : State S) (space : PacketNumberSpace)
    (v : PacketSpace) : AntiAmp (State.withPacketSpace st space v) ↔ AntiAmp st := by
  cases space <;> simp [AntiAmp, State.withPacketSpace]

private theorem noteInitialCrypto_antiAmp {S : Type} (st : State S)
    (level : EncryptionLevel) (data : Bytes) :
    AntiAmp (State.noteInitialCrypto st level data) ↔ AntiAmp st := by
  unfold State.noteInitialCrypto
  cases level <;> simp [AntiAmp]

private theorem applyReceivedAck_antiAmp {S : Type} (state st' : State S)
    (space : PacketNumberSpace) (now : Time)
    (largestAcked ackDelayRaw firstAckRange : Nat) (ranges : List (Nat × Nat))
    (h : applyReceivedAck state space now largestAcked ackDelayRaw firstAckRange ranges = .ok st')
    (hA : AntiAmp state) : AntiAmp st' := by
  unfold applyReceivedAck at h
  cases hdec : decodeAck (peerAckDelayExponent state) largestAcked ackDelayRaw firstAckRange ranges with
  | error e => simp [hdec] at h
  | ok ack =>
      simp only [hdec] at h
      cases hsp : PacketSpace.onAck (state.packetSpace space) now ack state.handshakeConfirmed with
      | error e => simp [hsp] at h
      | ok p =>
          simp only [hsp] at h
          simp only [Except.ok.injEq] at h
          subst st'
          exact (withPacketSpace_antiAmp state space p.fst).mpr hA

private theorem applyStreamFrameToState_antiAmp {S : Type} (state st' : State S) (frame : Frame)
    (h : applyStreamFrameToState state frame = .ok st') (hA : AntiAmp state) : AntiAmp st' := by
  unfold applyStreamFrameToState at h
  cases hrec : StreamTable.receiveFrame state.streams frame with
  | error e => simp [hrec] at h
  | ok triple =>
      rcases triple with ⟨streams', outFrames, outActions⟩
      simp only [hrec] at h
      simp only [Except.ok.injEq] at h
      subst st'
      by_cases hf : outFrames.isEmpty = true
      · simp only [hf, ite_true]
        simpa [AntiAmp] using hA
      · simp only [hf, Bool.false_eq_true, ite_false]
        have hh := (withPacketSpace_antiAmp { state with streams := streams' } .application
          { ({ state with streams := streams' }).applicationSpace with
            retransmitFrames :=
              ({ state with streams := streams' }).applicationSpace.retransmitFrames ++
                outFrames }).mpr hA
        simpa [AntiAmp] using hh

private theorem applyReceivedFrameAt_antiAmp {S : Type} (now : Time) (state st' : State S)
    (space : PacketNumberSpace) (frame : Frame)
    (h : applyReceivedFrameAt now state space frame = .ok st')
    (hA : AntiAmp state) : AntiAmp st' := by
  unfold applyReceivedFrameAt at h
  split at h
  · simp at h
  · cases frame with
    | padding =>
        simp at h; subst st'; exact hA
    | ping =>
        simp at h; subst st'; exact hA
    | crypto offset data =>
        simp only at h
        cases hrcv : (state.packetSpace space).cryptoRecv.receiveData offset.value data false with
        | error e => simp [hrcv] at h
        | ok recv' =>
            simp only [hrcv] at h
            simp only [Except.ok.injEq] at h
            subst st'
            exact (withPacketSpace_antiAmp state space
              { state.packetSpace space with cryptoRecv := recv' }).mpr hA
    | handshakeDone =>
        simp only at h
        exact applyHandshakeDone_antiAmp state st' h hA
    | newConnectionId sequence retirePriorTo cid resetToken =>
        simp only at h
        exact applyNewConnectionIdFrame_antiAmp state st' sequence.value retirePriorTo.value cid
          resetToken h hA
    | retireConnectionId sequence =>
        simp only at h
        exact applyRetireConnectionIdFrame_antiAmp state st' sequence.value h hA
    | ack largestAcked ackDelay firstAckRange ranges =>
        simp only at h
        exact applyReceivedAck_antiAmp state st' space now largestAcked.value ackDelay.value
          firstAckRange.value (ranges.map (fun pair => (pair.1.value, pair.2.value))) h hA
    | ackEcn largestAcked ackDelay firstAckRange ranges _ _ _ =>
        simp only at h
        exact applyReceivedAck_antiAmp state st' space now largestAcked.value ackDelay.value
          firstAckRange.value (ranges.map (fun pair => (pair.1.value, pair.2.value))) h hA
    | stream _ _ _ _ =>
        simp only at h
        exact applyStreamFrameToState_antiAmp state st' _ h hA
    | resetStream _ _ _ =>
        simp only at h
        exact applyStreamFrameToState_antiAmp state st' _ h hA
    | stopSending _ _ =>
        simp only at h
        exact applyStreamFrameToState_antiAmp state st' _ h hA
    | maxData _ =>
        simp only at h
        exact applyStreamFrameToState_antiAmp state st' _ h hA
    | maxStreamData _ _ =>
        simp only at h
        exact applyStreamFrameToState_antiAmp state st' _ h hA
    | maxStreams _ _ =>
        simp only at h
        exact applyStreamFrameToState_antiAmp state st' _ h hA
    | dataBlocked _ =>
        simp only at h
        exact applyStreamFrameToState_antiAmp state st' _ h hA
    | streamDataBlocked _ _ =>
        simp only at h
        exact applyStreamFrameToState_antiAmp state st' _ h hA
    | streamsBlocked _ _ =>
        simp only at h
        exact applyStreamFrameToState_antiAmp state st' _ h hA
    | connectionClose errorCode frameType reason =>
        simp only [Except.ok.injEq] at h
        subst st'
        simpa [AntiAmp, State.enterClosed, State.clearTransient] using hA
    | connectionCloseApp errorCode reason =>
        simp only [Except.ok.injEq] at h
        subst st'
        simpa [AntiAmp, State.enterClosed, State.clearTransient] using hA
    | newToken data => simp at h
    | pathChallenge data => simp at h
    | pathResponse data => simp at h

private theorem applyReceivedFramesAt_antiAmp {S : Type} (now : Time)
    (space : PacketNumberSpace) :
    ∀ (frames : List Frame) (state st' : State S),
      applyReceivedFramesAt now state space frames = .ok st' →
      AntiAmp state → AntiAmp st' := by
  intro frames
  induction frames with
  | nil =>
      intro state st' h hA
      unfold applyReceivedFramesAt at h
      simp at h
      subst st'
      exact hA
  | cons f rest ih =>
      intro state st' h hA
      unfold applyReceivedFramesAt at h
      by_cases hcl : state.status = .closed
      · simp [hcl] at h
        subst st'
        exact hA
      · simp only [hcl, ite_false] at h
        cases hstep : applyReceivedFrameAt now state space f with
        | error e => simp [hstep] at h
        | ok next =>
            simp only [hstep] at h
            exact ih next st' h (applyReceivedFrameAt_antiAmp now state next space f hstep hA)

private theorem applyDecodedPacket_antiAmp {S : Type} (state st' : State S)
    (now : Time) (pkt : DecodedPacket)
    (h : applyDecodedPacket state now pkt = .ok st')
    (hA : AntiAmp state) : AntiAmp st' := by
  let state0 : State S :=
    match pkt.headerType with
    | some .initial =>
        if state.peerInitialScid = [] then
          { state with activeDcid := pkt.scid, peerInitialScid := pkt.scid }
        else state
    | _ => state
  let sp0 := state0.packetSpace pkt.space
  let spAck := { sp0 with ack := sp0.ack.receive pkt.packetNumber now }
  let state1 := state0.withPacketSpace pkt.space spAck
  unfold applyDecodedPacket at h
  split at h
  · simp at h
  · dsimp only at h
    split at h
    · simp at h
    · rename_i a next heq
      change applyReceivedFramesAt now state1 pkt.space pkt.frames = .ok next at heq
      have hAntiState1 : AntiAmp state1 := by
        dsimp only [state1, state0]
        cases pkt.headerType with
        | none =>
            exact (withPacketSpace_antiAmp state pkt.space _).mpr hA
        | some ht =>
            cases ht with
            | initial =>
                by_cases hsc : state.peerInitialScid = []
                · simp only [hsc, ite_true]
                  have hs0 : AntiAmp
                      { state with activeDcid := pkt.scid, peerInitialScid := pkt.scid } := by
                    simpa [AntiAmp] using hA
                  exact (withPacketSpace_antiAmp
                    { state with activeDcid := pkt.scid, peerInitialScid := pkt.scid }
                    pkt.space _).mpr hs0
                · simp only [hsc, ite_false]
                  exact (withPacketSpace_antiAmp state pkt.space _).mpr hA
            | zeroRtt =>
                exact (withPacketSpace_antiAmp state pkt.space _).mpr hA
            | handshake =>
                exact (withPacketSpace_antiAmp state pkt.space _).mpr hA
            | retry =>
                exact (withPacketSpace_antiAmp state pkt.space _).mpr hA
      have hAntiNext : AntiAmp next :=
        applyReceivedFramesAt_antiAmp now pkt.space pkt.frames state1 next heq hAntiState1
      split at h
      · split at h
        · simp only [Except.ok.injEq] at h
          subst st'
          exact markPeerAddressValidated_antiAmp next hAntiNext
        · simp only [Except.ok.injEq] at h
          subst st'
          exact hAntiNext
      · split at h
        · simp only [Except.ok.injEq] at h
          subst st'
          simp [AntiAmp]
        · simp only [Except.ok.injEq] at h
          subst st'
          exact hAntiNext

private theorem foldHandshakeEvents_antiAmp {S : Type} (prim : CryptoPrimitives)
    (tlsConfig : TlsConfig) (st st' : State S) (events : List HandshakeEvent)
    (h : foldHandshakeEvents prim tlsConfig st events = .ok st')
    (hA : AntiAmp st) : AntiAmp st' := by
  unfold foldHandshakeEvents at h
  cases hproc : processEvents tlsConfig prim events with
  | error e => simp [hproc] at h
  | ok result =>
      simp only [hproc] at h
      have hst1 : AntiAmp (installInstalledKeys st result.keys) :=
        installInstalledKeys_antiAmp st result.keys hA
      have hst2 : AntiAmp
          (enqueueCryptoWrites (installInstalledKeys st result.keys) result.crypto) :=
        enqueueCryptoWrites_antiAmp _ result.crypto hst1
      split at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · split at h
            · simp only [Except.ok.injEq] at h
              subst st'
              simpa [AntiAmp, State.refreshIdleDeadline, applyPeerActiveConnectionIdLimit]
                using hst2
            · simp only [Except.ok.injEq] at h
              subst st'
              simpa [AntiAmp, State.refreshIdleDeadline, applyPeerActiveConnectionIdLimit]
                using hst2
      · simp only [Except.ok.injEq] at h
        subst st'
        exact hst2

private theorem drainHandshakeSession_antiAmp {S : Type} (prim : CryptoPrimitives)
    (handshake : Handshake S) (tlsConfig : TlsConfig) (st st' : State S)
    (h : drainHandshakeSession prim handshake tlsConfig st = .ok st')
    (hA : AntiAmp st) : AntiAmp st' := by
  unfold drainHandshakeSession at h
  cases hsession : st.session with
  | none =>
      simp [hsession] at h
      subst st'
      exact hA
  | some s =>
      simp only [hsession] at h
      cases hdrain : handshake.drain s with
      | error e => simp [hdrain] at h
      | ok pair =>
          rcases pair with ⟨s', events⟩
          simp only [hdrain] at h
          have hst0 : AntiAmp { st with session := some s' } := by
            simpa [AntiAmp] using hA
          exact foldHandshakeEvents_antiAmp prim tlsConfig { st with session := some s' } st'
            events h hst0

private theorem feedHandshakeSession_antiAmp {S : Type} (prim : CryptoPrimitives)
    (handshake : Handshake S) (tlsConfig : TlsConfig) (st st' : State S)
    (phase : TlsPhase) (data : Bytes)
    (h : feedHandshakeSession prim handshake tlsConfig st phase data = .ok st')
    (hA : AntiAmp st) : AntiAmp st' := by
  unfold feedHandshakeSession at h
  cases hsession : st.session with
  | none =>
      simp [hsession] at h
      subst st'
      exact hA
  | some s =>
      simp only [hsession] at h
      cases hfeed : handshake.feed s phase data with
      | error e => simp [hfeed] at h
      | ok pair =>
          rcases pair with ⟨s', events⟩
          simp only [hfeed] at h
          have hst0 : AntiAmp { st with session := some s' } := by
            simpa [AntiAmp] using hA
          cases hfold : foldHandshakeEvents prim tlsConfig { st with session := some s' } events with
          | error f => simp [hfold] at h
          | ok st1 =>
              simp only [hfold] at h
              have hst1 : AntiAmp st1 :=
                foldHandshakeEvents_antiAmp prim tlsConfig { st with session := some s' } st1
                  events hfold hst0
              exact drainHandshakeSession_antiAmp prim handshake tlsConfig st1 st' h hst1

private theorem withCryptoFedOffset_antiAmp {S : Type} (st : State S)
    (space : PacketNumberSpace) (n : Nat) :
    AntiAmp (withCryptoFedOffset st space n) ↔ AntiAmp st := by
  cases space <;> simp [AntiAmp, withCryptoFedOffset]

private theorem feedSpaceCrypto_antiAmp {S : Type} (prim : CryptoPrimitives)
    (handshake : Handshake S) (tlsConfig : TlsConfig) (st st' : State S)
    (space : PacketNumberSpace) (phase : TlsPhase)
    (h : feedSpaceCrypto prim handshake tlsConfig st space phase = .ok st')
    (hA : AntiAmp st) : AntiAmp st' := by
  unfold feedSpaceCrypto at h
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq] at h
    subst st'
    exact hA
  · cases hfeed : feedHandshakeSession prim handshake tlsConfig st phase
        (newlyContiguousCrypto (st.packetSpace space).cryptoRecv (cryptoFedOffset st space)) with
    | error f => simp [hfeed] at h
    | ok st1 =>
        simp only [hfeed, Except.ok.injEq] at h
        subst st'
        have hst1 : AntiAmp st1 :=
          feedHandshakeSession_antiAmp prim handshake tlsConfig st st1 phase
            (newlyContiguousCrypto (st.packetSpace space).cryptoRecv (cryptoFedOffset st space))
            hfeed hA
        exact (withCryptoFedOffset_antiAmp st1 space _).mpr hst1

private theorem driveHandshakeLevels_antiAmp {S : Type} (prim : CryptoPrimitives)
    (handshake : Handshake S) (tlsConfig : TlsConfig) (st st' : State S)
    (h : driveHandshakeLevels prim handshake tlsConfig st = .ok st')
    (hA : AntiAmp st) : AntiAmp st' := by
  unfold driveHandshakeLevels at h
  cases h1 : feedSpaceCrypto prim handshake tlsConfig st .initial .plaintext with
  | error f => simp [h1] at h
  | ok st1 =>
      simp only [h1] at h
      have hst1 : AntiAmp st1 :=
        feedSpaceCrypto_antiAmp prim handshake tlsConfig st st1 .initial .plaintext h1 hA
      cases h2 : feedSpaceCrypto prim handshake tlsConfig st1 .handshake .handshake with
      | error f => simp [h2] at h
      | ok st2 =>
          simp only [h2] at h
          have hst2 : AntiAmp st2 :=
            feedSpaceCrypto_antiAmp prim handshake tlsConfig st1 st2 .handshake .handshake h2 hst1
          exact feedSpaceCrypto_antiAmp prim handshake tlsConfig st2 st' .application .application h hst2

private theorem closeWithCode_antiAmp {S : Type} (st : State S) (code : Nat)
    (hA : AntiAmp st) : AntiAmp (closeWithCode st code) := by
  unfold closeWithCode
  exact enterClosed_antiAmp st _ hA

private theorem closeOnHandshakeFailure_antiAmp {S : Type} (handshake : Handshake S)
    (st : State S) (failure : HandshakeFailure) (hA : AntiAmp st) :
    AntiAmp (closeOnHandshakeFailure handshake st failure) := by
  unfold closeOnHandshakeFailure
  cases hab : abortHandshakeSession handshake st with
  | error e =>
      unfold closeWithCode
      exact enterClosed_antiAmp _ _ (by simpa [AntiAmp] using hA)
  | ok stAborted =>
      unfold closeWithCode
      exact enterClosed_antiAmp _ _
        (abortHandshakeSession_antiAmp handshake st stAborted hab hA)

private theorem assembleDatagram_antiAmp {S : Type} (prim : CryptoPrimitives)
    (st st' : State S) (space : PacketNumberSpace) (frames : List Frame) (datagram : Bytes)
    (h : State.assembleDatagram prim st space frames = .ok (st', datagram)) :
    AntiAmp st' := by
  cases space
  all_goals
    unfold State.assembleDatagram at h
    dsimp only at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · split at h
                · simp at h
                · rename_i asmRes asmDatagram asmSendState asmHeq
                  split at h
                  · simp at h
                  · cases ha : antiAmplificationAllows st (List.length asmDatagram) with
                    | false => simp [ha] at h
                    | true =>
                        simp only [ha, Bool.not_true, Bool.false_eq_true, ite_false] at h
                        simp only [Except.ok.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨hst', _⟩
                        rw [← hst']
                        by_cases hc : frames.any frameIsAckEliciting = true
                        · simp only [hc, ite_true]
                          cases hv : st.peerAddressValidated with
                          | true => left; simp [State.touchActivity, State.withPacketSpace, hv]
                          | false =>
                              right
                              simp [antiAmplificationAllows, hv] at ha
                              simpa [AntiAmp, State.touchActivity, State.withPacketSpace, hv] using ha
                        · simp only [hc]
                          cases hv : st.peerAddressValidated with
                          | true => left; simp [State.withPacketSpace, hv]
                          | false =>
                              right
                              simp [antiAmplificationAllows, hv] at ha
                              simpa [AntiAmp, State.withPacketSpace, hv] using ha

private theorem assembleDatagramBlocked_antiAmp {S : Type} (prim : CryptoPrimitives)
    (st st' : State S) (space : PacketNumberSpace) (frames : List Frame) (datagram : Bytes)
    (h : State.assembleDatagramBlocked prim st space frames = .ok (.ok (st', datagram))) :
    AntiAmp st' := by
  unfold State.assembleDatagramBlocked at h
  cases hsub : State.assembleDatagram prim st space frames with
  | ok result =>
      rcases result with ⟨s1, d1⟩
      simp only [hsub] at h
      injection h with hinner
      injection hinner with hpair
      injection hpair with hst' hdat
      subst st'
      subst datagram
      exact assembleDatagram_antiAmp prim st s1 space frames d1 hsub
  | error e =>
      simp only [hsub] at h
      by_cases hvi : e = ConnectionError.invalidState
      · subst hvi
        cases hsub2 : State.assembleDatagram prim { st with peerAddressValidated := true }
            space frames with
        | ok result => simp [hsub2] at h
        | error e2 =>
            by_cases hvi2 : e2 = ConnectionError.invalidState
            · subst hvi2
              simp [hsub2] at h
            · simp [hsub2] at h
      · simp at h

private theorem sendFramesInSpace_antiAmp {S : Type} (prim : CryptoPrimitives)
    (now : Time) (st st' : State S) (space : PacketNumberSpace)
    (frames : List Frame) (actions actions' : List Action)
    (h : sendFramesInSpace prim now st space frames actions = .ok (st', actions'))
    (hA : AntiAmp st) : AntiAmp st' := by
  unfold sendFramesInSpace at h
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact hA
  · split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact hA
    · split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact hA
      · split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          exact hA
        · split at h
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩
            simpa [AntiAmp] using hA
          · cases hb : State.assembleDatagramBlocked prim { st with currentTime := now } space frames with
            | error e => simp [hb] at h
            | ok r =>
                cases r with
                | error b =>
                    cases b with
                    | congestion =>
                        simp only [hb] at h
                        rcases h with ⟨rfl, _⟩
                        exact hA
                    | antiAmplification =>
                        simp only [hb] at h
                        rcases h with ⟨rfl, _⟩
                        simpa [AntiAmp] using hA
                | ok p =>
                    rcases p with ⟨st1, datagram⟩
                    simp only [hb, Except.ok.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, _⟩
                    exact assembleDatagramBlocked_antiAmp prim _ st1 space frames datagram hb

private theorem releaseHeldList_antiAmp {S : Type} (prim : CryptoPrimitives) (now : Time)
    (queue : List HeldSend) :
    ∀ (st st' : State S) (actions actions' : List Action),
      releaseHeldList prim now st queue actions = .ok (st', actions') →
      AntiAmp st → AntiAmp st' := by
  induction queue with
  | nil =>
      intro st st' actions actions' h hA
      unfold releaseHeldList at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      simpa [AntiAmp] using hA
  | cons head rest ih =>
      intro st st' actions actions' h hA
      unfold releaseHeldList at h
      dsimp only at h
      split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        simpa [AntiAmp] using hA
      · split at h
        · rename_i hdisc
          exact ih st st' actions actions' h hA
        · split at h
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩
            simpa [AntiAmp] using hA
          · cases hsb : State.assembleDatagram prim { st with currentTime := now }
                head.space head.frames with
            | error e =>
                cases e with
                | invalidState =>
                    simp [hsb] at h
                    rcases h with ⟨rfl, _⟩
                    simpa [AntiAmp] using hA
                | _ => simp [hsb] at h
            | ok p =>
                rcases p with ⟨st1, datagram⟩
                simp only [hsb] at h
                have hAnti1 : AntiAmp st1 :=
                  assembleDatagram_antiAmp prim _ st1 head.space head.frames datagram hsb
                cases hcl : head.cryptoLevel with
                | none =>
                    simp only [hcl] at h
                    exact ih st1 st' (actions ++ [.sendDatagram datagram]) actions' h hAnti1
                | some lev =>
                    simp only [hcl] at h
                    have hAnti2 : AntiAmp (st1.withPacketSpace head.space
                        { st1.packetSpace head.space with
                          cryptoSendOffset :=
                            (st1.packetSpace head.space).cryptoSendOffset + head.cryptoLength }) :=
                      (withPacketSpace_antiAmp st1 head.space _).mpr hAnti1
                    exact ih _ st' _ actions' h hAnti2

private theorem releaseHeldSends_antiAmp {S : Type} (prim : CryptoPrimitives) (now : Time)
    (st st' : State S) (actions actions' : List Action)
    (h : releaseHeldSends prim now st actions = .ok (st', actions'))
    (hA : AntiAmp st) : AntiAmp st' := by
  unfold releaseHeldSends at h
  cases hq : st.heldSends with
  | nil =>
      simp only [hq, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact hA
  | cons head rest =>
      simp only [hq] at h
      exact releaseHeldList_antiAmp prim now (head :: rest) st st' actions actions' h hA

private theorem flushRetransmitSpace_antiAmp {S : Type} (prim : CryptoPrimitives)
    (now : Time) (st st' : State S) (space : PacketNumberSpace)
    (actions actions' : List Action)
    (h : flushRetransmitSpace prim now st space actions = .ok (st', actions'))
    (hA : AntiAmp st) : AntiAmp st' := by
  unfold flushRetransmitSpace at h
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact hA
  · split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact hA
    · split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact hA
      · split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          exact (withPacketSpace_antiAmp st space _).mpr hA
        · split at h
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩
            exact (withPacketSpace_antiAmp st space _).mpr hA
          · split at h
            · simp only [Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩
              exact hA
            · cases hb : State.assembleDatagramBlocked prim { st with currentTime := now }
                  space ((st.packetSpace space).retransmitFrames) with
              | error e => simp [hb] at h
              | ok r =>
                  cases r with
                  | error b =>
                      cases b with
                      | congestion =>
                          simp only [hb] at h
                          rcases h with ⟨rfl, _⟩
                          exact hA
                      | antiAmplification =>
                          simp only [hb] at h
                          rcases h with ⟨rfl, _⟩
                          have hstQ : AntiAmp (st.withPacketSpace space
                              { (st.packetSpace space) with retransmitFrames := [] }) :=
                            (withPacketSpace_antiAmp st space _).mpr hA
                          simpa [AntiAmp] using hstQ
                  | ok p =>
                      rcases p with ⟨st1, datagram⟩
                      simp only [hb, Except.ok.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨hst', _⟩
                      have hAnti1 := assembleDatagramBlocked_antiAmp prim _ st1 space
                        ((st.packetSpace space).retransmitFrames) datagram hb
                      rw [← hst']
                      exact (withPacketSpace_antiAmp st1 space _).mpr hAnti1

private theorem flushAllRetransmits_antiAmp {S : Type} (prim : CryptoPrimitives)
    (now : Time) (st st' : State S) (actions actions' : List Action)
    (h : flushAllRetransmits prim now st actions = .ok (st', actions'))
    (hA : AntiAmp st) : AntiAmp st' := by
  unfold flushAllRetransmits at h
  cases h1 : flushRetransmitSpace prim now st .initial actions with
  | error e => simp [h1] at h
  | ok p1 =>
      rcases p1 with ⟨st1, acts1⟩
      simp only [h1] at h
      have hAnti1 := flushRetransmitSpace_antiAmp prim now st st1 .initial actions acts1 h1 hA
      cases h2 : flushRetransmitSpace prim now st1 .handshake acts1 with
      | error e => simp [h2] at h
      | ok p2 =>
          rcases p2 with ⟨st2, acts2⟩
          simp only [h2] at h
          have hAnti2 := flushRetransmitSpace_antiAmp prim now st1 st2 .handshake acts1 acts2 h2 hAnti1
          exact flushRetransmitSpace_antiAmp prim now st2 st' .application acts2 actions' h hAnti2

private theorem flushCryptoQueue_antiAmp {S : Type} (prim : CryptoPrimitives)
    (queue : List (EncryptionLevel × Bytes)) :
    ∀ (st st' : State S) (actions actions' : List Action),
      flushCryptoQueue prim st queue actions = .ok (st', actions') →
      AntiAmp st → AntiAmp st' := by
  induction queue with
  | nil =>
      intro st st' actions actions' h hA
      unfold flushCryptoQueue at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      simpa [AntiAmp] using hA
  | cons item rest ih =>
      rcases item with ⟨level, data⟩
      intro st st' actions actions' h hA
      unfold flushCryptoQueue at h
      dsimp only at h
      cases hspace : spaceOfCryptoLevel level with
      | none => simp [hspace] at h
      | some space =>
          simp only [hspace] at h
          split at h
          · exact ih st st' actions actions' h hA
          · split at h
            · simp only [Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩
              simpa [AntiAmp] using hA
            · split at h
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, _⟩
                simpa [AntiAmp] using hA
              · split at h
                · cases hb : State.assembleDatagramBlocked prim st space
                      [Frame.crypto ⟨(st.packetSpace space).cryptoSendOffset, by assumption⟩ data] with
                  | error e => simp [hb] at h
                  | ok r =>
                      cases r with
                      | error b =>
                          cases b with
                          | congestion =>
                              simp only [hb] at h
                              rcases h with ⟨rfl, _⟩
                              simpa [AntiAmp] using hA
                          | antiAmplification =>
                              simp only [hb] at h
                              rcases h with ⟨rfl, _⟩
                              have hHeld : AntiAmp (State.noteInitialCrypto
                                  { st with
                                      pendingCrypto := rest
                                      heldSends := st.heldSends ++
                                        [{ space := space
                                           frames := [Frame.crypto ⟨(st.packetSpace space).cryptoSendOffset, by assumption⟩ data]
                                           cryptoLevel := some level
                                           cryptoLength := data.length }] }
                                  level data) := by
                                simpa [AntiAmp] using (noteInitialCrypto_antiAmp
                                  { st with
                                      pendingCrypto := rest
                                      heldSends := st.heldSends ++
                                        [{ space := space
                                           frames := [Frame.crypto ⟨(st.packetSpace space).cryptoSendOffset, by assumption⟩ data]
                                           cryptoLevel := some level
                                           cryptoLength := data.length }] }
                                  level data).mpr (by simpa [AntiAmp] using hA)
                              simpa [AntiAmp] using hHeld
                      | ok p =>
                          rcases p with ⟨st1, datagram⟩
                          simp only [hb] at h
                          have hAnti1 := assembleDatagramBlocked_antiAmp prim st st1 space
                            [Frame.crypto ⟨(st.packetSpace space).cryptoSendOffset, by assumption⟩ data]
                            datagram hb
                          have hAntiAdvanced : AntiAmp (st1.withPacketSpace space
                              { st1.packetSpace space with
                                cryptoSendOffset :=
                                  (st.packetSpace space).cryptoSendOffset + data.length }) :=
                            (withPacketSpace_antiAmp st1 space _).mpr hAnti1
                          have hAnti2 : AntiAmp (State.noteInitialCrypto
                              (st1.withPacketSpace space
                                { st1.packetSpace space with
                                  cryptoSendOffset :=
                                    (st.packetSpace space).cryptoSendOffset + data.length })
                              level data) :=
                            (noteInitialCrypto_antiAmp _ level data).mpr hAntiAdvanced
                          exact ih _ st' _ actions' h hAnti2
                · simp at h

private theorem flushPendingCrypto_antiAmp {S : Type} (prim : CryptoPrimitives)
    (st st' : State S) (actions' : List Action)
    (h : flushPendingCrypto prim st = .ok (st', actions'))
    (hA : AntiAmp st) : AntiAmp st' := by
  unfold flushPendingCrypto at h
  exact flushCryptoQueue_antiAmp prim st.pendingCrypto st st' [] actions' h hA

private theorem emitAckForSpace_antiAmp {S : Type} (prim : CryptoPrimitives) (now : Time)
    (st st' : State S) (space : PacketNumberSpace) (actions actions' : List Action)
    (h : emitAckForSpace prim now st space actions = .ok (st', actions'))
    (hA : AntiAmp st) : AntiAmp st' := by
  unfold emitAckForSpace at h
  dsimp only at h
  cases hf : AckRanges.frameFields (st.packetSpace space).ack now with
  | none =>
      simp only [hf, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact hA
  | some fields =>
      simp only [hf] at h
      cases ha : ackFrameOfFields fields with
      | none =>
          simp only [ha, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          exact hA
      | some frame =>
          simp only [ha] at h
          exact sendFramesInSpace_antiAmp prim now st st' space [frame] actions actions' h hA

private theorem emitAcksOrdered_antiAmp {S : Type} (prim : CryptoPrimitives) (now : Time) :
    ∀ (spaces : List PacketNumberSpace) (st st' : State S)
      (actions actions' : List Action),
      emitAcksOrdered prim now st actions spaces = .ok (st', actions') →
      AntiAmp st → AntiAmp st' := by
  intro spaces
  induction spaces with
  | nil =>
      intro st st' actions actions' h hA
      unfold emitAcksOrdered at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact hA
  | cons sp rest ih =>
      intro st st' actions actions' h hA
      unfold emitAcksOrdered at h
      cases h1 : emitAckForSpace prim now st sp actions with
      | error e => simp [h1] at h
      | ok p =>
          rcases p with ⟨st1, acts1⟩
          simp only [h1] at h
          exact ih st1 st' acts1 actions' h
            (emitAckForSpace_antiAmp prim now st st1 sp actions acts1 h1 hA)

private theorem emitAcks_antiAmp {S : Type} (prim : CryptoPrimitives) (now : Time)
    (st st' : State S) (actions actions' : List Action)
    (spaces : List PacketNumberSpace)
    (h : emitAcks prim now st actions spaces = .ok (st', actions'))
    (hA : AntiAmp st) : AntiAmp st' := by
  unfold emitAcks at h
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact hA
  · exact emitAcksOrdered_antiAmp prim now _ st st' actions actions' h hA

private theorem emitProbes_antiAmp {S : Type} (prim : CryptoPrimitives) (now : Time) :
    ∀ (spaces : List PacketNumberSpace) (st st' : State S)
      (actions actions' : List Action),
      emitProbes prim now st actions spaces = .ok (st', actions') →
      AntiAmp st → AntiAmp st' := by
  intro spaces
  induction spaces with
  | nil =>
      intro st st' actions actions' h hA
      unfold emitProbes at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact hA
  | cons sp rest ih =>
      intro st st' actions actions' h hA
      unfold emitProbes at h
      cases h1 : sendFramesInSpace prim now st sp [Frame.ping] actions with
      | error e => simp [h1] at h
      | ok p =>
          rcases p with ⟨st1, acts1⟩
          simp only [h1] at h
          exact ih st1 st' acts1 actions' h
            (sendFramesInSpace_antiAmp prim now st st1 sp [Frame.ping] actions acts1 h1 hA)

private theorem sendApplicationFrames_antiAmp {S : Type} (prim : CryptoPrimitives)
    (now : Time) (st st' : State S) (frames : List Frame) (actions' : List Action)
    (h : sendApplicationFrames prim now st frames = .ok (st', actions'))
    (hA : AntiAmp st) : AntiAmp st' := by
  unfold sendApplicationFrames at h
  dsimp only at h
  split at h
  · cases hb : State.assembleDatagramBlocked prim { st with currentTime := now }
        .application frames with
    | error e => simp [hb] at h
    | ok r =>
        cases r with
        | error b =>
            cases b with
            | congestion => simp [hb] at h
            | antiAmplification =>
                simp only [hb] at h
                rcases h with ⟨rfl, _⟩
                simpa [AntiAmp] using hA
        | ok p =>
            simp only [hb] at h
            rcases h with ⟨rfl, _⟩
            simpa [AntiAmp] using hA
  · cases hb : State.assembleDatagramBlocked prim { st with currentTime := now }
        .application frames with
    | error e => simp [hb] at h
    | ok r =>
        cases r with
        | error b =>
            cases b with
            | congestion => simp [hb] at h
            | antiAmplification =>
                simp only [hb] at h
                rcases h with ⟨rfl, _⟩
                simpa [AntiAmp] using hA
        | ok p =>
            rcases p with ⟨st1, datagram⟩
            simp only [hb, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩
            exact assembleDatagramBlocked_antiAmp prim _ st1 .application frames datagram hb

private theorem processClosingDatagram_antiAmp {S : Type} (prim : CryptoPrimitives)
    (handshake : Handshake S) (now : Time) (state st' : State S)
    (bytes : Bytes) (actions' : List Action)
    (h : processClosingDatagram prim handshake now state bytes = .ok (st', actions'))
    (hA : AntiAmp state) : AntiAmp st' := by
  unfold processClosingDatagram at h
  generalize hacc :
    ({ state with
        bytesReceived := state.bytesReceived + bytes.length
        lastActivity := now
        currentTime := now } : State S) =
    accepted at h
  dsimp only at h
  have hadm : AntiAmp accepted := by
    rw [← hacc]
    rcases hA with hv | hb
    · exact Or.inl (by simpa using hv)
    · exact Or.inr (by
        have hle : state.bytesReceived ≤ state.bytesReceived + bytes.length :=
          Nat.le_add_right _ _
        have hmul := Nat.mul_le_mul_left 3 hle
        simpa [Nat.mul_add] using Nat.le_trans hb hmul)
  split at h
  · simp at h
  · cases hscan : scanClosingPackets (bytes.length + 1) prim accepted bytes with
    | error e => simp [hscan] at h
    | ok o =>
        cases o with
        | some info =>
            simp only [hscan] at h
            cases hab : abortHandshakeSession handshake accepted with
            | error e => simp [hab] at h
            | ok stAborted =>
                simp only [hab, Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, _⟩
                exact enterClosed_antiAmp _ _
                  (abortHandshakeSession_antiAmp handshake accepted stAborted hab hadm)
        | none =>
            simp only [hscan] at h
            exact releaseHeldSends_antiAmp prim now accepted st' [] actions' h hadm

private theorem retransmitCloseFrame_antiAmp {S : Type} (prim : CryptoPrimitives)
    (now : Time) (st st' : State S) (actions' : List Action)
    (h : retransmitCloseFrame prim now st = .ok (st', actions'))
    (hA : AntiAmp st) : AntiAmp st' := by
  unfold retransmitCloseFrame at h
  split at h
  · cases hf : st.closeFrame with
    | none =>
        simp [hf] at h
        rcases h with ⟨rfl, _⟩
        exact hA
    | some frame =>
        cases hs : st.closePacketSpace with
        | none =>
            simp [hf, hs] at h
            rcases h with ⟨rfl, _⟩
            exact hA
        | some space =>
            simp only [hf, hs] at h
            exact sendFramesInSpace_antiAmp prim now st st' space [frame] [] actions' h hA
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact hA

private theorem handleLocalClose_antiAmp {S : Type} (prim : CryptoPrimitives)
    (handshake : Handshake S) (now : Time) (state st' : State S)
    (application : Bool) (code : Nat) (reason : Bytes) (actions' : List Action)
    (h : handleLocalClose prim handshake now state application code reason = .ok (st', actions'))
    (hA : AntiAmp state) : AntiAmp st' := by
  have hAntiBase : AntiAmp (State.clearTransient state) := clearTransient_antiAmp state hA
  have hAntiOpened : ∀ (frame : Frame) (space? : Option PacketNumberSpace)
      (stAborted : State S),
      abortHandshakeSession handshake
        { State.clearTransient state with
            status := .closing
            closeInfo := some (localCloseInfo code reason)
            idleDeadline := none
            closingDeadline := some (now + closingDrainTimeoutNs)
            closeFrame := some frame
            closePacketSpace := space? } = .ok stAborted →
      AntiAmp stAborted := by
    intro frame space? stAborted hab
    apply abortHandshakeSession_antiAmp
    · exact hab
    · simpa [AntiAmp, State.clearTransient] using hAntiBase
  cases application with
  | false =>
      unfold handleLocalClose at h
      dsimp only at h
      simp only [Bool.false_eq_true, ite_false] at h
      cases hframe : transportCloseFrame code reason with
      | none => simp [hframe] at h
      | some frame =>
          simp only [hframe] at h
          cases hspace : State.transportCloseSpace state with
          | none =>
              simp only [hspace] at h
              cases hab : abortHandshakeSession handshake
                  { State.clearTransient state with
                      status := .closing
                      closeInfo := some (localCloseInfo code reason)
                      idleDeadline := none
                      closingDeadline := some (now + closingDrainTimeoutNs)
                      closeFrame := some frame
                      closePacketSpace := none } with
              | error e => simp [hab] at h
              | ok stAborted =>
                  simp only [hab, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, _⟩
                  exact hAntiOpened frame none stAborted hab
          | some space =>
              simp only [hspace] at h
              cases hab : abortHandshakeSession handshake
                  { State.clearTransient state with
                      status := .closing
                      closeInfo := some (localCloseInfo code reason)
                      idleDeadline := none
                      closingDeadline := some (now + closingDrainTimeoutNs)
                      closeFrame := some frame
                      closePacketSpace := some space } with
              | error e => simp [hab] at h
              | ok stAborted =>
                  simp only [hab] at h
                  cases hsend : sendFramesInSpace prim now stAborted space [frame] [] with
                  | error e => simp [hsend] at h
                  | ok p =>
                      rcases p with ⟨stSent, acts⟩
                      simp only [hsend, Except.ok.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, _⟩
                      exact sendFramesInSpace_antiAmp prim now stAborted stSent space [frame] []
                        acts hsend (hAntiOpened frame (some space) stAborted hab)
  | true =>
      unfold handleLocalClose at h
      dsimp only at h
      simp only [ite_true] at h
      cases hframe : applicationCloseFrame code reason with
      | none => simp [hframe] at h
      | some frame =>
          simp only [hframe] at h
          cases hspace : State.applicationCloseSpace state with
          | none =>
              simp only [hspace] at h
              cases hab : abortHandshakeSession handshake
                  { State.clearTransient state with
                      status := .closing
                      closeInfo := some (localCloseInfo code reason)
                      idleDeadline := none
                      closingDeadline := some (now + closingDrainTimeoutNs)
                      closeFrame := some frame
                      closePacketSpace := none } with
              | error e => simp [hab] at h
              | ok stAborted =>
                  simp only [hab, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, _⟩
                  exact hAntiOpened frame none stAborted hab
          | some space =>
              simp only [hspace] at h
              cases hab : abortHandshakeSession handshake
                  { State.clearTransient state with
                      status := .closing
                      closeInfo := some (localCloseInfo code reason)
                      idleDeadline := none
                      closingDeadline := some (now + closingDrainTimeoutNs)
                      closeFrame := some frame
                      closePacketSpace := some space } with
              | error e => simp [hab] at h
              | ok stAborted =>
                  simp only [hab] at h
                  cases hsend : sendFramesInSpace prim now stAborted space [frame] [] with
                  | error e => simp [hsend] at h
                  | ok p =>
                      rcases p with ⟨stSent, acts⟩
                      simp only [hsend, Except.ok.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, _⟩
                      exact sendFramesInSpace_antiAmp prim now stAborted stSent space [frame] []
                        acts hsend (hAntiOpened frame (some space) stAborted hab)

private theorem adoptRetryState_antiAmp {S : Type} (prim : CryptoPrimitives)
    (state st' : State S) (header : LongHeader) (retryPacketNoTag : Bytes)
    (h : adoptRetryState prim state header retryPacketNoTag = .ok st')
    (hA : AntiAmp state) : AntiAmp st' := by
  unfold adoptRetryState at h
  cases hv : validateRetryPacket prim state header retryPacketNoTag with
  | error e => simp [hv] at h
  | ok _ =>
      simp only [hv] at h
      cases hk : KeyTable.withInitialKeys prim header.scid state.config.role with
      | error e => simp [hk] at h
      | ok fresh =>
          simp only [hk, Except.ok.injEq] at h
          subst st'
          simpa [AntiAmp] using hA

private theorem applyRetryPacket_antiAmp {S : Type} (prim : CryptoPrimitives)
    (state st' : State S) (pkt : DecodedPacket) (actions' : List Action)
    (h : applyRetryPacket prim state pkt = .ok (st', actions'))
    (hA : AntiAmp state) : AntiAmp st' := by
  unfold applyRetryPacket at h
  cases hrh : pkt.retryHeader with
  | none =>
      cases hnt : pkt.retryPacketNoTag with
      | none => simp [hrh, hnt] at h
      | some noTag => simp [hrh, hnt] at h
  | some header =>
      cases hnt : pkt.retryPacketNoTag with
      | none => simp [hrh, hnt] at h
      | some noTag =>
          simp only [hrh, hnt] at h
          cases hadopt : adoptRetryState prim state header noTag with
          | error e => simp [hadopt] at h
          | ok adopted =>
              simp only [hadopt] at h
              exact flushPendingCrypto_antiAmp prim adopted st' actions' h
                (adoptRetryState_antiAmp prim state adopted header noTag hadopt hA)

private theorem applyOnePacket_antiAmp {S : Type} (prim : CryptoPrimitives)
    (handshake : Handshake S) (tlsConfig : TlsConfig) (now : Time)
    (state st' : State S) (pkt : DecodedPacket) (actions' : List Action)
    (h : applyOnePacket prim handshake tlsConfig now state pkt = .ok (st', actions'))
    (hA : AntiAmp state) : AntiAmp st' := by
  unfold applyOnePacket at h
  cases hrh : pkt.retryHeader with
  | some _ =>
      simp only [hrh] at h
      exact applyRetryPacket_antiAmp prim state st' pkt actions' h hA
  | none =>
      simp only [hrh] at h
      cases hdec : applyDecodedPacket state now pkt with
      | error e => simp [hdec] at h
      | ok stApplied =>
          simp only [hdec] at h
          have hAntiApplied : AntiAmp stApplied :=
            applyDecodedPacket_antiAmp state stApplied now pkt hdec hA
          have hAntiApplied0 : AntiAmp { stApplied with pendingStreamActions := [] } := by
            simpa [AntiAmp] using hAntiApplied
          split at h
          · cases hab : abortHandshakeSession handshake
                { stApplied with pendingStreamActions := [] } with
            | error e => simp [hab] at h
            | ok stAborted =>
                simp only [hab, Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, _⟩
                exact abortHandshakeSession_antiAmp handshake _
                  stAborted hab hAntiApplied0
          · cases hdrive : driveHandshakeLevels prim handshake tlsConfig
                { stApplied with pendingStreamActions := [] } with
            | error failure =>
                simp only [hdrive, Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, _⟩
                exact closeOnHandshakeFailure_antiAmp handshake _ failure hAntiApplied0
            | ok stFed =>
                simp only [hdrive] at h
                have hAntiFed := driveHandshakeLevels_antiAmp prim handshake tlsConfig _
                  stFed hdrive hAntiApplied0
                have hAntiFedR := refreshRecoveryForPeerParams_antiAmp stFed hAntiFed
                cases hflush : flushPendingCrypto prim (refreshRecoveryForPeerParams stFed) with
                | error e => simp [hflush] at h
                | ok p =>
                    rcases p with ⟨stFlushed, acts⟩
                    simp only [hflush] at h
                    have hAntiFlushed := flushPendingCrypto_antiAmp prim
                      (refreshRecoveryForPeerParams stFed) stFlushed acts hflush hAntiFedR
                    cases hret : flushAllRetransmits prim now stFlushed acts with
                    | error e => simp [hret] at h
                    | ok p2 =>
                        rcases p2 with ⟨stEnd, datagramActs⟩
                        simp only [hret, Except.ok.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, _⟩
                        exact flushAllRetransmits_antiAmp prim now stFlushed stEnd acts
                          datagramActs hret hAntiFlushed

private theorem processDecodedPacketList_antiAmp {S : Type} (prim : CryptoPrimitives)
    (handshake : Handshake S) (tlsConfig : TlsConfig) (now : Time) :
    ∀ (packets : List DecodedPacket) (state st' : State S)
      (actions actions' : List Action) (ackSpaces : List PacketNumberSpace),
      processDecodedPacketList prim handshake tlsConfig now state actions ackSpaces packets
        = .ok (st', actions') →
      AntiAmp state → AntiAmp st' := by
  intro packets
  induction packets with
  | nil =>
      intro state st' actions actions' ackSpaces h hA
      unfold processDecodedPacketList at h
      exact emitAcks_antiAmp prim now state st' actions actions' ackSpaces h hA
  | cons pkt rest ih =>
      intro state st' actions actions' ackSpaces h hA
      unfold processDecodedPacketList at h
      split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact hA
      · cases hop : applyOnePacket prim handshake tlsConfig now state pkt with
        | error e => simp [hop] at h
        | ok p =>
            rcases p with ⟨st1, acts1⟩
            simp only [hop] at h
            exact ih st1 st' (actions ++ acts1) actions' (noteAckSpace ackSpaces pkt) h
              (applyOnePacket_antiAmp prim handshake tlsConfig now state st1 pkt acts1 hop hA)

private theorem processIncrementalPackets_antiAmp {S : Type} (prim : CryptoPrimitives)
    (handshake : Handshake S) (tlsConfig : TlsConfig) (now : Time) :
    ∀ (fuel : Nat) (remaining : Bytes) (state st' : State S)
      (actions actions' : List Action) (ackSpaces : List PacketNumberSpace),
      processIncrementalPackets fuel prim handshake tlsConfig now remaining state actions
        ackSpaces = .ok (st', actions') →
      AntiAmp state → AntiAmp st' := by
  intro fuel
  induction fuel with
  | zero =>
      intro remaining state st' actions actions' ackSpaces h hA
      unfold processIncrementalPackets at h
      dsimp only at h
      split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact hA
      · cases remaining with
        | nil =>
            simp only at h
            exact emitAcks_antiAmp prim now state st' actions actions' ackSpaces h hA
        | cons b bs =>
            simp at h
  | succ fuel ih =>
      intro remaining state st' actions actions' ackSpaces h hA
      unfold processIncrementalPackets at h
      dsimp only at h
      split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact hA
      · cases remaining with
        | nil =>
            simp only at h
            exact emitAcks_antiAmp prim now state st' actions actions' ackSpaces h hA
        | cons b bs =>
            cases hdec : decodeFirstPacket prim state (b :: bs) with
            | error e => simp [hdec] at h
            | ok p =>
                rcases p with ⟨pkt, rest⟩
                simp only [hdec] at h
                cases hop : applyOnePacket prim handshake tlsConfig now state pkt with
                | error e => simp [hop] at h
                | ok p2 =>
                    rcases p2 with ⟨st1, acts1⟩
                    simp only [hop] at h
                    exact ih rest st1 st' (actions ++ acts1) actions'
                      (noteAckSpace ackSpaces pkt) h
                      (applyOnePacket_antiAmp prim handshake tlsConfig now state st1 pkt acts1 hop hA)

private theorem drainAfterReceive_antiAmp {S : Type} (prim : CryptoPrimitives)
    (now : Time) (st st' : State S) (actions actions' : List Action)
    (h : drainAfterReceive prim now st actions = .ok (st', actions'))
    (hA : AntiAmp st) : AntiAmp st' := by
  unfold drainAfterReceive at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact hA
  · cases hrel : releaseHeldSends prim now st actions with
    | error e => simp [hrel] at h
    | ok p =>
        rcases p with ⟨st1, acts1⟩
        simp only [hrel] at h
        have hAnti1 := releaseHeldSends_antiAmp prim now st st1 actions acts1 hrel hA
        split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          exact hAnti1
        · cases hflush : flushCryptoQueue prim st1 st1.pendingCrypto acts1 with
          | error e => simp [hflush] at h
          | ok p2 =>
              rcases p2 with ⟨st2, acts2⟩
              simp only [hflush] at h
              have hAnti2 := flushCryptoQueue_antiAmp prim st1.pendingCrypto st1 st2 acts1 acts2
                hflush hAnti1
              cases hret : flushAllRetransmits prim now st2 acts2 with
              | error e => simp [hret] at h
              | ok p3 =>
                  rcases p3 with ⟨st3, acts3⟩
                  simp only [hret] at h
                  have hAnti3 := flushAllRetransmits_antiAmp prim now st2 st3 acts2 acts3
                    hret hAnti2
                  exact releaseHeldSends_antiAmp prim now st3 st' acts3 actions' h hAnti3

private def probeFold {S : Type} (now : Time)
    (acc : State S × List PacketNumberSpace) (space : PacketNumberSpace) :
    State S × List PacketNumberSpace :=
  ((applySpaceTimeout acc.1 space now).1,
    if (applySpaceTimeout acc.1 space now).2 = true then acc.2 ++ [space] else acc.2)

private theorem applySpaceTimeout_fst_antiAmp {S : Type} (st : State S)
    (space : PacketNumberSpace) (now : Time) (hA : AntiAmp st) :
    AntiAmp (applySpaceTimeout st space now).1 := by
  unfold applySpaceTimeout
  dsimp only
  split
  · exact hA
  · exact (withPacketSpace_antiAmp st space _).mpr hA

private theorem probeFold_fst_antiAmp {S : Type} (now : Time)
    (acc : State S × List PacketNumberSpace) (space : PacketNumberSpace)
    (hA : AntiAmp acc.1) : AntiAmp (probeFold now acc space).1 := by
  unfold probeFold
  exact applySpaceTimeout_fst_antiAmp acc.1 space now hA

private theorem foldl_probeFold_antiAmp {S : Type} (now : Time)
    (spaces : List PacketNumberSpace) (init : State S × List PacketNumberSpace)
    (hA : AntiAmp init.1) : AntiAmp (spaces.foldl (probeFold now) init).1 := by
  induction spaces generalizing init with
  | nil => simpa using hA
  | cons sp rest ih =>
      simp only [List.foldl_cons]
      exact ih (probeFold now init sp) (probeFold_fst_antiAmp now init sp hA)

private theorem flushPendingCreditFrames_antiAmp {S : Type} (prim : CryptoPrimitives)
    (now : Time) (st st' : State S) (actions' : List Action)
    (h : flushPendingCreditFrames prim now st = .ok (st', actions'))
    (hA : AntiAmp st) : AntiAmp st' := by
  unfold flushPendingCreditFrames at h
  cases hq : st.pendingCreditFrames with
  | nil =>
      simp only [hq, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact hA
  | cons frame rest =>
      simp only [hq] at h
      split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact hA
      · cases hsend : sendApplicationFrames prim now st (frame :: rest) with
        | error e =>
            cases e with
            | invalidState =>
                simp only [hsend, Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, _⟩
                exact hA
            | _ => simp [hsend] at h
        | ok p =>
            rcases p with ⟨stSent, acts⟩
            simp only [hsend, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩
            have hAnti := sendApplicationFrames_antiAmp prim now st stSent
              (frame :: rest) acts hsend hA
            simpa [AntiAmp] using hAnti

private theorem flushAfterOpenHandler_antiAmp {S : Type} (prim : CryptoPrimitives) (now : Time)
    (st st' : State S) (actions actions' : List Action)
    (h : flushAfterOpenHandler prim now (.ok (st, actions)) = .ok (st', actions'))
    (hA : AntiAmp st) : AntiAmp st' := by
  unfold flushAfterOpenHandler at h
  dsimp only at h
  split at h
  · cases hflush : flushPendingCreditFrames prim now st with
    | error e => simp [hflush] at h
    | ok p =>
        rcases p with ⟨stF, creditActs⟩
        simp only [hflush, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        exact flushPendingCreditFrames_antiAmp prim now st stF creditActs hflush hA
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact hA

private theorem stepOpen_antiAmp {S : Type} (prim : CryptoPrimitives)
    (handshake : Handshake S) (now : Time) (st st' : State S) (ev : Event)
    (actions : List Action)
    (h : stepOpen prim handshake now st ev = .ok (st', actions))
    (hAnti : AntiAmp st) : AntiAmp st' := by
  unfold stepOpen at h
  cases ev with
  | receiveDatagram bytes =>
      dsimp only at h
      generalize hacc :
        (State.touchActivity
          ({ st with
              bytesReceived := st.bytesReceived + bytes.length
              currentTime := now } : State S) now) = accepted at h
      have hAntiAccepted : AntiAmp accepted := by
        rw [← hacc]
        apply touchActivity_antiAmp
        rcases hAnti with hv | hb
        · exact Or.inl (by simpa using hv)
        · exact Or.inr (by
            have hle : st.bytesReceived ≤ st.bytesReceived + bytes.length :=
              Nat.le_add_right _ _
            have hmul := Nat.mul_le_mul_left 3 hle
            simpa [Nat.mul_add] using Nat.le_trans hb hmul)
      split at h
      · simp at h
      · split at h
        · cases hdec : decodeDatagram prim st bytes with
          | error e => simp [hdec] at h
          | ok packets =>
              simp only [hdec] at h
              split at h
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, _⟩
                exact hAnti
              · cases hrel : releaseHeldSends prim now accepted [] with
                | error e => simp [hrel] at h
                | ok p =>
                    rcases p with ⟨stRel, relActs⟩
                    simp only [hrel] at h
                    have hAntiRel := releaseHeldSends_antiAmp prim now accepted stRel [] relActs
                      hrel hAntiAccepted
                    cases hproc : processDecodedPacketList prim handshake
                        (tlsConfigOf st.config) now stRel relActs [] packets with
                    | error e => simp [hproc] at h
                    | ok p2 =>
                        rcases p2 with ⟨stP, actsP⟩
                        simp only [hproc] at h
                        exact drainAfterReceive_antiAmp prim now stP st' actsP actions h
                          (processDecodedPacketList_antiAmp prim handshake _ now packets
                            stRel stP relActs actsP [] hproc hAntiRel)
        · cases hrel : releaseHeldSends prim now accepted [] with
          | error e => simp [hrel] at h
          | ok p =>
              rcases p with ⟨stRel, relActs⟩
              simp only [hrel] at h
              have hAntiRel := releaseHeldSends_antiAmp prim now accepted stRel [] relActs
                hrel hAntiAccepted
              cases hproc : processIncrementalPackets (bytes.length + 1) prim handshake
                  (tlsConfigOf st.config) now bytes stRel relActs [] with
              | error e => simp [hproc] at h
              | ok p2 =>
                  rcases p2 with ⟨stP, actsP⟩
                  simp only [hproc] at h
                  exact drainAfterReceive_antiAmp prim now stP st' actsP actions h
                    (processIncrementalPackets_antiAmp prim handshake _ now (bytes.length + 1)
                      bytes stRel stP relActs actsP [] hproc hAntiRel)
  | timerExpired =>
      dsimp only at h
      split at h
      · cases hab : abortHandshakeSession handshake st with
        | error e => simp [hab] at h
        | ok stAborted =>
            simp only [hab, Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩
            exact enterClosed_antiAmp _ _
              (abortHandshakeSession_antiAmp handshake st stAborted hab hAnti)
      · split at h
        · cases hnd : st.nextDeadline with
          | some deadline =>
              simp only [hnd, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩
              exact hAnti
          | none =>
              simp only [hnd, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩
              exact hAnti
        · generalize hfold :
            (List.foldl
              (fun acc space =>
                ((applySpaceTimeout acc.fst space now).fst,
                  if (applySpaceTimeout acc.fst space now).snd = true
                  then acc.snd ++ [space] else acc.snd))
              (({ st with currentTime := now } : State S), [])
              [PacketNumberSpace.initial, PacketNumberSpace.handshake,
                PacketNumberSpace.application]) = folded at h
          have hAntiFolded : AntiAmp folded.1 := by
            rw [← hfold]
            change AntiAmp
              (([PacketNumberSpace.initial, PacketNumberSpace.handshake,
                  PacketNumberSpace.application].foldl (probeFold now)
                (({ st with currentTime := now } : State S), []))).1
            apply foldl_probeFold_antiAmp
            simpa [AntiAmp] using hAnti
          split at h
          · simp at h
          · rename_i x st2 acts2 heq
            have hAnti2 := flushAllRetransmits_antiAmp prim now folded.1 st2 [] acts2
              heq hAntiFolded
            split at h
            · simp at h
            · rename_i y st3 acts3 heq2
              have hAnti3 := emitProbes_antiAmp prim now _ _ st3 _ acts3 heq2 hAnti2
              cases hnd : st3.nextDeadline with
              | some deadline =>
                  simp only [hnd, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, _⟩
                  exact hAnti3
              | none =>
                  simp only [hnd, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, _⟩
                  exact hAnti3
  | issueConnectionId cid token =>
      dsimp only at h
      cases h1 : applyIssueConnectionId st cid token with
      | error e => simp [h1] at h
      | ok st1 =>
          simp only [h1, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          exact applyIssueConnectionId_antiAmp st st1 cid token h1 hAnti
  | retireConnectionId sequence =>
      dsimp only at h
      cases h1 : applyRetireConnectionId st sequence with
      | error e => simp [h1] at h
      | ok st1 =>
          simp only [h1, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          exact applyRetireConnectionId_antiAmp st st1 sequence h1 hAnti
  | openStream kind =>
      dsimp only at h
      cases h1 : StreamTable.openStream st.streams kind with
      | error e => simp [h1] at h
      | ok p =>
          rcases p with ⟨sid, streams'⟩
          simp only [h1, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          simpa [AntiAmp] using hAnti
  | acceptStream =>
      dsimp only at h
      cases hq : st.streams.acceptQueue with
      | nil =>
          simp only [hq, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          exact hAnti
      | cons sid rest =>
          simp only [hq] at h
          cases h1 : StreamTable.acceptStream st.streams with
          | error e => simp [h1] at h
          | ok p =>
              rcases p with ⟨sid', streams'⟩
              simp only [h1, Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩
              simpa [AntiAmp] using hAnti
  | writeStream sid data fin =>
      dsimp only at h
      split at h
      · simp at h
      · cases h1 : StreamTable.write st.streams sid data fin with
        | error e => simp [h1] at h
        | ok p =>
            rcases p with ⟨streams', frames⟩
            simp only [h1] at h
            have hAntiStreams : AntiAmp { st with streams := streams' } := by
              simpa [AntiAmp] using hAnti
            exact sendApplicationFrames_antiAmp prim now _ st' frames actions h hAntiStreams
  | finishStream sid =>
      dsimp only at h
      split at h
      · simp at h
      · cases h1 : StreamTable.finish st.streams sid with
        | error e => simp [h1] at h
        | ok p =>
            rcases p with ⟨streams', frames⟩
            simp only [h1] at h
            have hAntiStreams : AntiAmp { st with streams := streams' } := by
              simpa [AntiAmp] using hAnti
            exact sendApplicationFrames_antiAmp prim now _ st' frames actions h hAntiStreams
  | resetStream sid code =>
      dsimp only at h
      split at h
      · simp at h
      · cases h1 : StreamTable.reset st.streams sid code with
        | error e => simp [h1] at h
        | ok p =>
            rcases p with ⟨streams', frames⟩
            simp only [h1] at h
            have hAntiStreams : AntiAmp { st with streams := streams' } := by
              simpa [AntiAmp] using hAnti
            exact sendApplicationFrames_antiAmp prim now _ st' frames actions h hAntiStreams
  | stopSending sid code =>
      dsimp only at h
      split at h
      · simp at h
      · cases h1 : StreamTable.stopSending st.streams sid code with
        | error e => simp [h1] at h
        | ok p =>
            rcases p with ⟨streams', frames⟩
            simp only [h1] at h
            have hAntiStreams : AntiAmp { st with streams := streams' } := by
              simpa [AntiAmp] using hAnti
            exact sendApplicationFrames_antiAmp prim now _ st' frames actions h hAntiStreams
  | readStream sid maxBytes =>
      dsimp only at h
      split at h
      · simp at h
      · cases h1 : StreamTable.read st.streams sid maxBytes with
        | error e => simp [h1] at h
        | ok p =>
            rcases p with ⟨data, fin, streams'⟩
            simp only [h1] at h
            split at h
            · cases h2 : StreamTable.replenishReadCredit streams' sid data.length with
              | error e => simp [h2] at h
              | ok p2 =>
                  rcases p2 with ⟨streams'', frames⟩
                  simp only [h2, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, _⟩
                  simpa [AntiAmp] using hAnti
            · simp only [Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩
              simpa [AntiAmp] using hAnti
  | close code reason =>
      dsimp only at h
      exact handleLocalClose_antiAmp prim handshake now st st' false code reason actions h hAnti
  | closeApplication code reason =>
      dsimp only at h
      exact handleLocalClose_antiAmp prim handshake now st st' true code reason actions h hAnti

theorem State.antiAmplification_preserved
    {S : Type} (st st' : State S) (prim : CryptoPrimitives)
    (handshake : Handshake S) (now : Time) (ev : Event)
    (actions : List Action)
    (hwf : State.WellFormed st)
    (h : step prim handshake now st ev = .ok (st', actions)) :
    st'.peerAddressValidated = true ∨
      st'.bytesSent ≤ 3 * st'.bytesReceived := by
  rcases hwf with ⟨_, _, _, _, hAnti, _, _⟩
  unfold step at h
  split at h
  · -- closed
    cases ev with
    | receiveDatagram bytes =>
        simp at h
        rcases h with ⟨rfl, rfl⟩
        exact hAnti
    | timerExpired =>
        simp at h
        rcases h with ⟨rfl, rfl⟩
        exact hAnti
    | openStream kind => simp at h
    | acceptStream => simp at h
    | writeStream sid data fin => simp at h
    | finishStream sid => simp at h
    | resetStream sid code => simp at h
    | stopSending sid code => simp at h
    | readStream sid maxBytes => simp at h
    | issueConnectionId cid token => simp at h
    | retireConnectionId sequence => simp at h
    | close code reason => simp at h
    | closeApplication code reason => simp at h
  · -- closing
    cases ev with
    | receiveDatagram bytes =>
        simp only at h
        exact processClosingDatagram_antiAmp prim handshake now st st' bytes actions h hAnti
    | timerExpired =>
        dsimp only at h
        split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          exact enterClosed_antiAmp st _ hAnti
        · split at h
          · split at h
            · simp at h
            · rename_i x st1 acts1 heq
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, _⟩
              exact retransmitCloseFrame_antiAmp prim now st st1 acts1 heq hAnti
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, _⟩
            exact enterClosed_antiAmp st _ hAnti
    | openStream kind => simp at h
    | acceptStream => simp at h
    | writeStream sid data fin => simp at h
    | finishStream sid => simp at h
    | resetStream sid code => simp at h
    | stopSending sid code => simp at h
    | readStream sid maxBytes => simp at h
    | issueConnectionId cid token => simp at h
    | retireConnectionId sequence => simp at h
    | close code reason => simp at h
    | closeApplication code reason => simp at h
  · -- open (handshaking or established)
    cases hstep : stepOpen prim handshake now st ev with
    | error e => simp [flushAfterOpenHandler, hstep] at h
    | ok p =>
        rcases p with ⟨st1, acts1⟩
        simp only [hstep] at h
        have hOpenAnti : AntiAmp st1 :=
          stepOpen_antiAmp prim handshake now st st1 ev acts1 hstep hAnti
        exact flushAfterOpenHandler_antiAmp prim now st1 st' acts1 actions h hOpenAnti

theorem State.idleTimeout_closes
    {S : Type} (st st' : State S) (prim : CryptoPrimitives)
    (handshake : Handshake S) (now t : Time) (actions : List Action)
    (hs : st.status = .handshaking ∨ st.status = .established)
    (hidle : st.idleDeadline = some t) (hnow : t ≤ now)
    (h : step prim handshake now st .timerExpired = .ok (st', actions)) :
    st'.status = .closed ∧ st'.closeInfo.isSome := by
  have hexp : State.idleExpired st now = true := by
    simp [State.idleExpired, hidle, hnow]
  unfold step at h
  rcases hs with hst | hst
  · rw [hst] at h
    dsimp only at h
    unfold flushAfterOpenHandler stepOpen at h
    dsimp only at h
    simp only [hexp, ite_true] at h
    cases hab : abortHandshakeSession handshake st with
    | error e => simp [hab] at h
    | ok stAborted =>
        simp only [hab] at h
        simp [State.enterClosed] at h
        rcases h with ⟨rfl, _⟩
        simp
  · rw [hst] at h
    dsimp only at h
    unfold flushAfterOpenHandler stepOpen at h
    dsimp only at h
    simp only [hexp, ite_true] at h
    cases hab : abortHandshakeSession handshake st with
    | error e => simp [hab] at h
    | ok stAborted =>
        simp only [hab] at h
        simp [State.enterClosed] at h
        rcases h with ⟨rfl, _⟩
        simp

theorem State.closed_no_send
    {S : Type} (st st' : State S) (prim : CryptoPrimitives)
    (handshake : Handshake S) (now : Time) (ev : Event)
    (actions : List Action)
    (hclosed : st.status = .closed)
    (h : step prim handshake now st ev = .ok (st', actions)) :
    st'.status = .closed ∧ actions = [] := by
  unfold step at h
  rw [hclosed] at h
  cases ev with
  | receiveDatagram bytes =>
      simp at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hclosed, rfl⟩
  | timerExpired =>
      simp at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hclosed, rfl⟩
  | openStream kind => simp at h
  | acceptStream => simp at h
  | writeStream sid data fin => simp at h
  | finishStream sid => simp at h
  | resetStream sid code => simp at h
  | stopSending sid code => simp at h
  | readStream sid maxBytes => simp at h
  | issueConnectionId cid token => simp at h
  | retireConnectionId sequence => simp at h
  | close code reason => simp at h
  | closeApplication code reason => simp at h

private def witnessCrypto : CryptoPrimitives :=
  { hkdfExtract := fun _ _ => .ok (List.replicate 32 0)
    hkdfExpandLabel := fun _ _ len => .ok (List.replicate len 0)
    aeadSeal := fun _ _ _ _ plaintext => .ok (plaintext ++ List.replicate 16 0)
    aeadOpen := fun _ _ _ _ _ => .error .authenticationFailed
    headerMask := fun _ _ _ => .ok [0, 0, 0, 0, 0] }

private def witnessHandshake : Handshake Unit :=
  { start := fun _ => .ok ((), [])
    feed := fun _ _ _ => .ok ((), [])
    drain := fun _ => .ok ((), [])
    abort := fun _ => .ok ((), []) }

private def witnessConfig (role : Endpoint) : Config :=
  { role := role
    localTransportParameters := {}
    initialDcid := [1, 2, 3, 4]
    localInitialScid := [5, 6, 7, 8]
    originalDcid := [1, 2, 3, 4]
    maxDatagramSize := 1200 }

private def witnessCreate (role : Endpoint) : Option (State Unit) :=
  match create (witnessConfig role) witnessCrypto witnessHandshake with
  | .ok (st, _) => some st
  | .error _ => none

private def witnessCreateSummary (role : Endpoint) : Option (Bool × Bool) :=
  match create (witnessConfig role) witnessCrypto witnessHandshake with
  | .ok (st, actions) => some (decide (State.WellFormed st), actions.isEmpty)
  | .error _ => none

example : witnessCreateSummary .client = some (true, true) := by
  decide

example : witnessCreateSummary .server = some (true, true) := by
  decide

private def witnessClientAntiAmpSummary : Option (Bool × Bool) :=
  match witnessCreate .client with
  | some st =>
      let result := step witnessCrypto witnessHandshake 0 st .timerExpired
      some (decide (State.WellFormed st),
        match result with
        | .ok (st', actions) =>
            actions.isEmpty &&
              decide (st'.peerAddressValidated = true ∨
                st'.bytesSent ≤ 3 * st'.bytesReceived)
        | .error _ => false)
  | none => none

example : witnessClientAntiAmpSummary = some (true, true) := by
  decide

private def witnessServerState? : Option (State Unit) :=
  match witnessCreate .server with
  | some st => some { st with bytesReceived := 1200, bytesSent := 3600 }
  | none => none

private def witnessServerAntiAmpSummary : Option (Bool × Bool) :=
  match witnessServerState? with
  | some st =>
      some (decide (State.WellFormed st),
        match step witnessCrypto witnessHandshake 0 st .timerExpired with
        | .ok (st', _) =>
            decide (st'.peerAddressValidated = true ∨
              st'.bytesSent ≤ 3 * st'.bytesReceived)
        | .error _ => false)
  | none => none

example : witnessServerAntiAmpSummary = some (true, true) := by
  decide

private def witnessIdleState? : Option (State Unit) :=
  match witnessCreate .client with
  | some st => some { st with idleDeadline := some 100 }
  | none => none

private def witnessIdleSummary : Option (Bool × Bool × Bool × Bool) :=
  match witnessIdleState? with
  | some st =>
      some (decide (st.status = .handshaking ∨ st.status = .established),
        decide (st.idleDeadline = some 100),
        match step witnessCrypto witnessHandshake 100 st .timerExpired with
        | .ok (st', _) =>
            decide (st'.status = .closed) && decide (st'.closeInfo.isSome)
        | .error _ => false,
        match step witnessCrypto witnessHandshake 50 st .timerExpired with
        | .ok (st', _) => decide (st'.status ≠ .closed)
        | .error _ => false)
  | none => none

example : witnessIdleSummary = some (true, true, true, true) := by
  decide

private def witnessClosedState? : Option (State Unit) :=
  match witnessCreate .client with
  | some st =>
      some { st with
          status := .closed
          closeInfo := some { errorCode := 0, source := .local } }
  | none => none

private def witnessClosedSummary : Option (Bool × Bool × Bool) :=
  match witnessClosedState? with
  | some st =>
      some (decide (st.status = .closed),
        match step witnessCrypto witnessHandshake 10 st (.receiveDatagram []) with
        | .ok (st', actions) =>
            decide (st'.status = .closed) && decide (actions = [])
        | .error _ => false,
        match step witnessCrypto witnessHandshake 10 st (.openStream .bidi) with
        | .error .connectionClosed => true
        | _ => false)
  | none => none

example : witnessClosedSummary = some (true, true, true) := by
  decide

#print axioms State.antiAmplification_preserved
#print axioms State.idleTimeout_closes
#print axioms State.closed_no_send

end Engine
end Connection
end Quic
