import Quic
import QuicCheck.Check

/-!
# Behavior contracts for `Quic.Connection.Ids`

Public-API contracts for the connection-ID manager: issuing connection IDs with fresh strictly
increasing sequence numbers and exact supplied CID/token bytes, sequence uniqueness and
non-reuse after retirement, terminal retirement with retained issued token history, active CID
routing, stateless-reset token binding and lookup, RFC 9000 §10.3 stateless-reset-token
non-reuse across active and retired entries, and typed refusals that preserve manager state,
each paired with valid controls at the RFC 9000 §10.3 token and §19.15 CID bounds. Retired
entries retain their issued token value as history while reset-token observation, reset-token
lookup and active routing remain active-only.
-/

namespace QuicCheck
namespace Contracts
namespace ConnectionIds

open Quic
open QuicCheck

private def entry (sequence : Nat) (cid : Bytes) (token : Option Bytes)
    (status : ConnectionIdStatus) : ConnectionIdEntry :=
  { sequence := sequence
    connectionId := cid
    statelessResetToken := token
    status := status }

private def manager (nextSeq activeLimit : Nat) (entries : List ConnectionIdEntry) :
    ConnectionIds :=
  { nextSeq := nextSeq, activeLimit := activeLimit, entries := entries }

private def cidA : Bytes := [0x0a, 0x0b, 0x0c]
private def cidB : Bytes := [0x1a, 0x1b, 0x1c]
private def cidC : Bytes := [0x2a]
private def cidD : Bytes := [0x3a, 0x3b]
private def cidEmpty : Bytes := []
private def cid20 : Bytes := List.replicate 20 0x11
private def cid21 : Bytes := List.replicate 21 0x11

private def tokA : Bytes :=
  [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07,
   0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f]
private def tokB : Bytes :=
  [0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17,
   0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f]
private def tokUnbound : Bytes := List.replicate 16 0x99
private def tok15 : Bytes := tokA.take 15
private def tok17 : Bytes := tokA ++ [0x10]

private def issueAfterRefusal (r : Except ConnectionIdError (Nat × ConnectionIds))
    (m : ConnectionIds) (cid : Bytes) (token : Option Bytes := none) :
    Option (Nat × ConnectionIds) :=
  match r with
  | .error _ =>
      match ConnectionIds.issue m cid token with
      | .ok result => some result
      | .error _ => none
  | .ok _ => none

private def retireThenIssue (m : ConnectionIds) (sequence : Nat) (cid : Bytes) :
    Except ConnectionIdError (Nat × ConnectionIds) :=
  match ConnectionIds.retire m sequence with
  | .ok m' => ConnectionIds.issue m' cid none
  | .error e => .error e

private def retireThenIssueAfterRefusal (r : Except ConnectionIdError (Nat × ConnectionIds))
    (m : ConnectionIds) (sequence : Nat) (cid : Bytes) :
    Option (Nat × ConnectionIds) :=
  match r with
  | .error _ =>
      match retireThenIssue m sequence cid with
      | .ok result => some result
      | .error _ => none
  | .ok _ => none

private def issueChecks (label : String) (m : ConnectionIds) (cid : Bytes) (token : Option Bytes)
    (expectedSeq : Nat) (expectedState : ConnectionIds) : List CheckCase :=
  match ConnectionIds.issue m cid token with
  | .ok (seq, m') =>
    [ checkEq s!"{label}/result" (.ok (expectedSeq, expectedState))
        (ConnectionIds.issue m cid token)
    , checkEq s!"{label}/input-nextSequence" expectedSeq (ConnectionIds.nextSequence m)
    , checkEq s!"{label}/returned-binds-nextSequence" (ConnectionIds.nextSequence m) seq
    , checkEq s!"{label}/returned-sequence" expectedSeq seq
    , checkEq s!"{label}/advances-nextSequence" (seq + 1) (ConnectionIds.nextSequence m')
    , checkEq s!"{label}/entry" [entry seq cid token .active]
        (ConnectionIds.activeEntries m')
    , checkEq s!"{label}/activeCount" 1 (ConnectionIds.activeCount m')
    ]
  | .error _ =>
    [ { label := s!"{label}/result-ok"
        passed := false
        detail := "expected ok, observed error" } ]

/-- Issuing stores the supplied CID and optional token bytes, returns a sequence number bound to
`nextSequence` before and after the call, and exposes exactly one active entry. -/
private def issueCases : List CheckCase :=
  issueChecks "no-token" (ConnectionIds.empty 4) cidA none 0
      (manager 1 4 [entry 0 cidA none .active])
    ++ issueChecks "with-16-byte-token" (ConnectionIds.empty 4) cidB (some tokA) 0
      (manager 1 4 [entry 0 cidB (some tokA) .active])
    ++ issueChecks "cid-length-1-control" (ConnectionIds.empty 4) cidC none 0
      (manager 1 4 [entry 0 cidC none .active])
    ++ issueChecks "cid-length-20-control" (ConnectionIds.empty 4) cid20 (some tokB) 0
      (manager 1 4 [entry 0 cid20 (some tokB) .active])

/-- Three consecutive issues return strictly increasing unique sequence numbers bound to the
pre-call `nextSequence` values, and `activeEntries` preserves the returned order. -/
private def chainCases : List CheckCase :=
  let m0 : ConnectionIds := ConnectionIds.empty 4
  match ConnectionIds.issue m0 cidA none with
  | .error _ =>
    [ { label := "three-issues/first-ok"
        passed := false
        detail := "expected ok, observed error" } ]
  | .ok (s0, m1) =>
    match ConnectionIds.issue m1 cidB none with
    | .error _ =>
      [ { label := "three-issues/second-ok"
          passed := false
          detail := "expected ok, observed error" } ]
    | .ok (s1, m2) =>
      match ConnectionIds.issue m2 cidC none with
      | .error _ =>
        [ { label := "three-issues/third-ok"
            passed := false
            detail := "expected ok, observed error" } ]
      | .ok (s2, m3) =>
        [ checkEq "three-issues/sequence-list" [0, 1, 2] [s0, s1, s2]
        , checkEq "three-issues/first-binds-nextSequence" (ConnectionIds.nextSequence m0) s0
        , checkEq "three-issues/second-binds-nextSequence" (ConnectionIds.nextSequence m1) s1
        , checkEq "three-issues/third-binds-nextSequence" (ConnectionIds.nextSequence m2) s2
        , checkEq "three-issues/first-advances-nextSequence" (s0 + 1)
            (ConnectionIds.nextSequence m1)
        , checkEq "three-issues/second-advances-nextSequence" (s1 + 1)
            (ConnectionIds.nextSequence m2)
        , checkEq "three-issues/third-advances-nextSequence" (s2 + 1)
            (ConnectionIds.nextSequence m3)
        , checkEq "three-issues/nextSequence" 3 (ConnectionIds.nextSequence m3)
        , checkEq "three-issues/strictly-increasing-unique" true
            (decide (s0 < s1) && decide (s1 < s2) && (s0 != s1) && (s1 != s2) && (s0 != s2))
        , checkEq "three-issues/entries"
            [entry 0 cidA none .active, entry 1 cidB none .active,
             entry 2 cidC none .active]
            (ConnectionIds.activeEntries m3)
        , checkEq "three-issues/entry-sequences" [0, 1, 2]
            ((ConnectionIds.activeEntries m3).map (fun e => e.sequence))
        ]

/-- Retiring an intermediate sequence does not allow reissuing it: the next issue takes the next
unused sequence, the retired entry stays retired, and its CID keeps refusing duplicate issuance. -/
private def nonReuseCases : List CheckCase :=
  let mBefore : ConnectionIds :=
    manager 3 4
      [entry 0 cidA none .active, entry 1 cidB none .active, entry 2 cidC none .active]
  let expectedAfter : ConnectionIds :=
    manager 4 4
      [entry 0 cidA none .active, entry 1 cidB none .retired,
       entry 2 cidC none .active, entry 3 cidD none .active]
  match ConnectionIds.retire mBefore 1 with
  | .error _ =>
    [ { label := "retire-then-issue/retire-ok"
        passed := false
        detail := "expected ok, observed error" } ]
  | .ok mRetired =>
    match ConnectionIds.issue mRetired cidD none with
    | .error _ =>
      [ { label := "retire-then-issue/issue-ok"
          passed := false
          detail := "expected ok, observed error" } ]
    | .ok (seq, mAfter) =>
      [ checkEq "retire-then-issue/nextSequence-before" 3
          (ConnectionIds.nextSequence mRetired)
      , checkEq "retire-then-issue/returned-binds-nextSequence"
          (ConnectionIds.nextSequence mRetired) seq
      , checkEq "retire-then-issue/returned-sequence" 3 seq
      , checkEq "retire-then-issue/advances-nextSequence" (seq + 1)
          (ConnectionIds.nextSequence mAfter)
      , checkEq "retire-then-issue/nextSequence-after" 4
          (ConnectionIds.nextSequence mAfter)
      , checkEq "retire-then-issue/result" (.ok (3, expectedAfter))
          (ConnectionIds.issue mRetired cidD none)
      , checkEq "retire-then-issue/activeEntries"
          [entry 0 cidA none .active, entry 2 cidC none .active,
           entry 3 cidD none .active]
          (ConnectionIds.activeEntries mAfter)
      , checkEq "retire-then-issue/retired-stays-retired" true
          (ConnectionIds.isRetired mAfter 1)
      , checkEq "retire-then-issue/retired-cid-none" none
          (ConnectionIds.route mAfter cidB)
      , checkEq "retire-then-issue/retired-cid-duplicate-refusal"
          (.error .duplicateConnectionId : Except ConnectionIdError (Nat × ConnectionIds))
          (ConnectionIds.issue mAfter cidB none)
      ]

/-- A refused issue consumes no sequence: a valid issue on the same input manager returns the
sequence and state of an untouched manager. -/
private def refusedIssueSequenceCases : List CheckCase :=
  let mDuplicate : ConnectionIds := manager 1 4 [entry 0 cidA none .active]
  let expectedDuplicateAfter := manager 2 4
    [entry 0 cidA none .active, entry 1 cidB none .active]
  let mEmpty : ConnectionIds := ConnectionIds.empty 4
  let expectedEmptyAfter := manager 1 4 [entry 0 cidA none .active]
  [ checkEq "refused-duplicate/refusal"
      (.error .duplicateConnectionId : Except ConnectionIdError (Nat × ConnectionIds))
      (ConnectionIds.issue mDuplicate cidA none)
  , checkEq "refused-duplicate/nextSequence-unchanged" 1
      (ConnectionIds.nextSequence mDuplicate)
  , checkEq "refused-duplicate/state" mDuplicate
      (manager 1 4 [entry 0 cidA none .active])
  , checkEq "refused-duplicate/next-valid-issue" (some (1, expectedDuplicateAfter))
      (issueAfterRefusal (ConnectionIds.issue mDuplicate cidA none) mDuplicate cidB none)
  , checkEq "refused-duplicate/control-untouched" (.ok (1, expectedDuplicateAfter))
      (ConnectionIds.issue (manager 1 4 [entry 0 cidA none .active]) cidB none)
  , checkEq "refused-token/refusal"
      (.error .invalidTokenLength : Except ConnectionIdError (Nat × ConnectionIds))
      (ConnectionIds.issue mEmpty cidA (some tok15))
  , checkEq "refused-token/nextSequence-unchanged" 0
      (ConnectionIds.nextSequence mEmpty)
  , checkEq "refused-token/next-valid-issue" (some (0, expectedEmptyAfter))
      (issueAfterRefusal (ConnectionIds.issue mEmpty cidA (some tok15)) mEmpty cidA none)
  , checkEq "refused-token/control-untouched" (.ok (0, expectedEmptyAfter))
      (ConnectionIds.issue (ConnectionIds.empty 4) cidA none)
  ]

/-- The maximum valid sequence `2^62 - 1` is accepted at `nextSeq = 2^62 - 1` with the returned
sequence bound to `nextSequence`, while `nextSeq = 2^62` refuses with `.sequenceExhausted` and
leaves `nextSequence` unchanged. -/
private def maxSequenceCases : List CheckCase :=
  let limit := ConnectionIds.sequenceLimit
  let expectedSeq := limit - 1
  let mMax : ConnectionIds := manager expectedSeq 4 []
  let expectedMaxState : ConnectionIds :=
    manager limit 4 [entry expectedSeq cidA none .active]
  let mExhausted : ConnectionIds := manager limit 4 []
  match ConnectionIds.issue mMax cidA none with
  | .error _ =>
    [ { label := "max-sequence/ok"
        passed := false
        detail := "expected ok, observed error" } ]
  | .ok (seq, m') =>
    [ checkEq "max-sequence/returned-binds-nextSequence"
        (ConnectionIds.nextSequence mMax) seq
    , checkEq "max-sequence/returned" expectedSeq seq
    , checkEq "max-sequence/advances-nextSequence" (seq + 1)
        (ConnectionIds.nextSequence m')
    , checkEq "max-sequence/nextSequence-after" limit
        (ConnectionIds.nextSequence m')
    , checkEq "max-sequence/result" (.ok (expectedSeq, expectedMaxState))
        (ConnectionIds.issue mMax cidA none)
    , checkEq "max-sequence/entry" [entry seq cidA none .active]
        (ConnectionIds.activeEntries m')
    , checkEq "max-sequence/exhausted-refused"
        (.error .sequenceExhausted : Except ConnectionIdError (Nat × ConnectionIds))
        (ConnectionIds.issue mExhausted cidA none)
    , checkEq "max-sequence/exhausted-keeps-nextSequence" limit
        (ConnectionIds.nextSequence mExhausted)
    , checkEq "max-sequence/exhausted-after-issue-refused"
        (.error .sequenceExhausted : Except ConnectionIdError (Nat × ConnectionIds))
        (ConnectionIds.issue m' cidB none)
    ]

def sequenceCases : List CheckCase :=
  chainCases ++ nonReuseCases ++ refusedIssueSequenceCases ++ maxSequenceCases

/-- Retirement marks the entry retired while retaining its issued token value as history, removes
it from active entries, routing and reset-token observation, preserves the other entries and
`nextSequence`, is terminal per sequence, and refuses unknown and already-retired sequences while
another active entry stays routable, token-bound and retirable. -/
def retireCases : List CheckCase :=
  let mThree : ConnectionIds :=
    manager 3 4
      [entry 0 cidA (some tokA) .active, entry 1 cidB none .active,
       entry 2 cidC (some tokB) .active]
  let mAfter0 : ConnectionIds :=
    manager 3 4
      [entry 0 cidA (some tokA) .retired, entry 1 cidB none .active,
       entry 2 cidC (some tokB) .active]
  let mAfter1 : ConnectionIds :=
    manager 3 4
      [entry 0 cidA (some tokA) .active, entry 1 cidB none .retired,
       entry 2 cidC (some tokB) .active]
  let e2 : ConnectionIdEntry := entry 2 cidC (some tokB) .active
  [ checkEq "active-with-token/result" (.ok mAfter0)
      (ConnectionIds.retire mThree 0)
  , checkEq "active-with-token/retired-entry-token-retained"
      [entry 0 cidA (some tokA) .retired, entry 1 cidB none .active, e2]
      (match ConnectionIds.retire mThree 0 with
       | .ok m' => m'.entries
       | .error _ => [])
  , checkEq "active-with-token/isRetired" true (ConnectionIds.isRetired mAfter0 0)
  , checkEq "active-with-token/activeEntries" [entry 1 cidB none .active, e2]
      (ConnectionIds.activeEntries mAfter0)
  , checkEq "active-with-token/activeCount" 2 (ConnectionIds.activeCount mAfter0)
  , checkEq "active-with-token/route-none" (none : Option ConnectionIdEntry)
      (ConnectionIds.route mAfter0 cidA)
  , checkEq "active-with-token/resetTokenOf-none" (none : Option Bytes)
      (ConnectionIds.resetTokenOf mAfter0 0)
  , checkEq "active-with-token/lookupResetToken-none" (none : Option ConnectionIdEntry)
      (ConnectionIds.lookupResetToken mAfter0 tokA)
  , checkEq "active-with-token/nextSequence-unchanged" (ConnectionIds.nextSequence mThree)
      (ConnectionIds.nextSequence mAfter0)
  , checkEq "active-with-token/other-entry-preserved" (some e2)
      (ConnectionIds.route mAfter0 cidC)
  , checkEq "active-with-token/other-token-preserved" (some tokB)
      (ConnectionIds.resetTokenOf mAfter0 2)
  , checkEq "active-with-token/other-token-lookup" (some e2)
      (ConnectionIds.lookupResetToken mAfter0 tokB)
  , checkEq "active-without-token/result" (.ok mAfter1)
      (ConnectionIds.retire mThree 1)
  , checkEq "active-without-token/isRetired" true (ConnectionIds.isRetired mAfter1 1)
  , checkEq "active-without-token/activeEntries"
      [entry 0 cidA (some tokA) .active, e2] (ConnectionIds.activeEntries mAfter1)
  , checkEq "active-without-token/activeCount" 2 (ConnectionIds.activeCount mAfter1)
  , checkEq "active-without-token/route-none" (none : Option ConnectionIdEntry)
      (ConnectionIds.route mAfter1 cidB)
  , checkEq "active-without-token/nextSequence-unchanged" (ConnectionIds.nextSequence mThree)
      (ConnectionIds.nextSequence mAfter1)
  , checkEq "unknown/nonempty" (.error .unknownSequence : Except ConnectionIdError ConnectionIds)
      (ConnectionIds.retire mThree 5)
  , checkEq "unknown/empty" (.error .unknownSequence : Except ConnectionIdError ConnectionIds)
      (ConnectionIds.retire (ConnectionIds.empty 4) 0)
  , checkEq "already-retired/result"
      (.error .alreadyRetired : Except ConnectionIdError ConnectionIds)
      (ConnectionIds.retire mAfter0 0)
  , checkEq "already-retired/chain"
      (.error .alreadyRetired : Except ConnectionIdError ConnectionIds)
      (match ConnectionIds.retire mThree 0 with
       | .ok m' => ConnectionIds.retire m' 0
       | .error e => .error e)
  , checkEq "control/retire-remaining-active" (.ok (manager 3 4
        [entry 0 cidA (some tokA) .retired, entry 1 cidB none .active,
         entry 2 cidC (some tokB) .retired]))
      (ConnectionIds.retire mAfter0 2)
  ]

/-- Active routing returns the exact issued entry bound to its sequence, CID, token and status;
unknown, empty and retired CIDs resolve to `none`, and a remaining active CID still resolves after
another entry is retired. -/
def routingCases : List CheckCase :=
  match ConnectionIds.issue (ConnectionIds.empty 4) cidA (some tokA) with
  | .error _ =>
    [ { label := "routing/setup-first-ok"
        passed := false
        detail := "expected ok, observed error" } ]
  | .ok (s0, m1) =>
    match ConnectionIds.issue m1 cidB none with
    | .error _ =>
      [ { label := "routing/setup-second-ok"
          passed := false
          detail := "expected ok, observed error" } ]
    | .ok (s1, m2) =>
      match ConnectionIds.issue m2 cidC none with
      | .error _ =>
        [ { label := "routing/setup-third-ok"
            passed := false
            detail := "expected ok, observed error" } ]
      | .ok (s2, m3) =>
        match ConnectionIds.retire m3 s1 with
        | .error _ =>
          [ { label := "routing/setup-retire-ok"
              passed := false
              detail := "expected ok, observed error" } ]
        | .ok m4 =>
          let e0 := entry s0 cidA (some tokA) .active
          let e2 := entry s2 cidC none .active
          let route0 := ConnectionIds.route m4 cidA
          let route2 := ConnectionIds.route m4 cidC
          [ checkEq "active-with-token/exact" (some e0) route0
          , checkEq "active-with-token/fields"
              (some (s0, cidA, (some tokA : Option Bytes), ConnectionIdStatus.active))
              (route0.map (fun e =>
                (e.sequence, e.connectionId, e.statelessResetToken, e.status)))
          , checkEq "active-without-token/exact" (some e2) route2
          , checkEq "active-without-token/fields"
              (some (s2, cidC, (none : Option Bytes), ConnectionIdStatus.active))
              (route2.map (fun e =>
                (e.sequence, e.connectionId, e.statelessResetToken, e.status)))
          , checkEq "unknown-cid/none" (none : Option ConnectionIdEntry)
              (ConnectionIds.route m4 cidD)
          , checkEq "empty-cid/none" (none : Option ConnectionIdEntry)
              (ConnectionIds.route m4 cidEmpty)
          , checkEq "retired-cid/none" (none : Option ConnectionIdEntry)
              (ConnectionIds.route m4 cidB)
          ]
          ++
          match ConnectionIds.retire m4 s0 with
          | .error _ =>
            [ { label := "routing/retire-second-ok"
                passed := false
                detail := "expected ok, observed error" } ]
          | .ok m5 =>
            let route2After := ConnectionIds.route m5 cidC
            [ checkEq "after-other-retire/remaining-exact" (some e2) route2After
            , checkEq "after-other-retire/remaining-fields"
                (some (s2, cidC, (none : Option Bytes), ConnectionIdStatus.active))
                (route2After.map (fun e =>
                  (e.sequence, e.connectionId, e.statelessResetToken, e.status)))
            , checkEq "after-other-retire/retired-cid-none"
                (none : Option ConnectionIdEntry) (ConnectionIds.route m5 cidA)
            ]

/-- Stateless-reset tokens bind to their active entries and sequences, unbound tokens and
tokenless sequences resolve to `none`, distinct tokens do not cross-bind, and token observation
and lookup become unavailable after the owning entry is retired while the retired entry retains
its issued token value as history and another active token stays bound. -/
def resetTokenCases : List CheckCase :=
  match ConnectionIds.issue (ConnectionIds.empty 4) cidA (some tokA) with
  | .error _ =>
    [ { label := "reset-token/setup-first-ok"
        passed := false
        detail := "expected ok, observed error" } ]
  | .ok (s0, m1) =>
    match ConnectionIds.issue m1 cidB none with
    | .error _ =>
      [ { label := "reset-token/setup-second-ok"
          passed := false
          detail := "expected ok, observed error" } ]
    | .ok (s1, m2) =>
      match ConnectionIds.issue m2 cidC (some tokB) with
      | .error _ =>
        [ { label := "reset-token/setup-third-ok"
            passed := false
            detail := "expected ok, observed error" } ]
      | .ok (s2, m3) =>
        let e0 := entry s0 cidA (some tokA) .active
        let e2 := entry s2 cidC (some tokB) .active
        let lookupA := ConnectionIds.lookupResetToken m3 tokA
        let lookupB := ConnectionIds.lookupResetToken m3 tokB
        [ checkEq "resetTokenOf/token-a-binds-sequence" (some tokA)
            (ConnectionIds.resetTokenOf m3 s0)
        , checkEq "resetTokenOf/token-b-binds-sequence" (some tokB)
            (ConnectionIds.resetTokenOf m3 s2)
        , checkEq "resetTokenOf/tokenless-entry" (none : Option Bytes)
            (ConnectionIds.resetTokenOf m3 s1)
        , checkEq "resetTokenOf/unknown-sequence" (none : Option Bytes)
            (ConnectionIds.resetTokenOf m3 7)
        , checkEq "lookupResetToken/token-a-exact" (some e0) lookupA
        , checkEq "lookupResetToken/token-a-fields"
            (some (s0, cidA, (some tokA : Option Bytes)))
            (lookupA.map (fun e => (e.sequence, e.connectionId, e.statelessResetToken)))
        , checkEq "lookupResetToken/token-b-exact" (some e2) lookupB
        , checkEq "lookupResetToken/token-b-fields"
            (some (s2, cidC, (some tokB : Option Bytes)))
            (lookupB.map (fun e => (e.sequence, e.connectionId, e.statelessResetToken)))
        , checkEq "lookupResetToken/unbound-token" (none : Option ConnectionIdEntry)
            (ConnectionIds.lookupResetToken m3 tokUnbound)
        , checkEq "lookupResetToken/no-cross-bind-a" false (lookupA == some e2)
        , checkEq "lookupResetToken/no-cross-bind-b" false (lookupB == some e0)
        ]
        ++
        match ConnectionIds.retire m3 s0 with
        | .error _ =>
          [ { label := "reset-token/retire-owner-ok"
              passed := false
              detail := "expected ok, observed error" } ]
        | .ok m4 =>
          let lookupBAfter := ConnectionIds.lookupResetToken m4 tokB
          [ checkEq "after-retirement/resetTokenOf-owner" (none : Option Bytes)
              (ConnectionIds.resetTokenOf m4 s0)
          , checkEq "after-retirement/lookupResetToken-owner"
              (none : Option ConnectionIdEntry) (ConnectionIds.lookupResetToken m4 tokA)
          , checkEq "after-retirement/retired-entry-token-retained"
              [entry s0 cidA (some tokA) .retired, entry s1 cidB none .active, e2]
              m4.entries
          , checkEq "after-retirement/control-token-b-resetTokenOf" (some tokB)
              (ConnectionIds.resetTokenOf m4 s2)
          , checkEq "after-retirement/control-token-b-lookup" (some e2) lookupBAfter
          , checkEq "after-retirement/control-token-b-fields"
              (some (s2, cidC, (some tokB : Option Bytes)))
              (lookupBAfter.map (fun e =>
                (e.sequence, e.connectionId, e.statelessResetToken)))
          , checkEq "after-retirement/tokenless-entry-unchanged" (none : Option Bytes)
              (ConnectionIds.resetTokenOf m4 s1)
          , checkEq "after-retirement/control-no-cross-bind" false
              (lookupBAfter == some e0)
          ]

/-- Invalid CID lengths and token lengths are refused with exact typed errors, leave the manager
state and `nextSequence` untouched, and are paired with valid bound controls in the same group. -/
private def shapeRefusalCases : List CheckCase :=
  let m : ConnectionIds := ConnectionIds.empty 4
  let expectedNoToken := manager 1 4 [entry 0 cidA none .active]
  let expectedWithToken := manager 1 4 [entry 0 cidA (some tokA) .active]
  [ checkEq "cid/empty-refused"
      (.error .invalidCidLength : Except ConnectionIdError (Nat × ConnectionIds))
      (ConnectionIds.issue m cidEmpty none)
  , checkEq "cid/empty-state-nextSequence" 0 (ConnectionIds.nextSequence m)
  , checkEq "cid/empty-state-activeEntries" [] (ConnectionIds.activeEntries m)
  , checkEq "cid/empty-state-activeCount" 0 (ConnectionIds.activeCount m)
  , checkEq "cid/empty-next-valid-issue" (some (0, expectedNoToken))
      (issueAfterRefusal (ConnectionIds.issue m cidEmpty none) m cidA none)
  , checkEq "cid/empty-control-untouched" (.ok (0, expectedNoToken))
      (ConnectionIds.issue (ConnectionIds.empty 4) cidA none)
  , checkEq "cid/21-refused"
      (.error .invalidCidLength : Except ConnectionIdError (Nat × ConnectionIds))
      (ConnectionIds.issue m cid21 none)
  , checkEq "cid/21-next-valid-issue" (some (0, expectedNoToken))
      (issueAfterRefusal (ConnectionIds.issue m cid21 none) m cidA none)
  , checkEq "cid/21-control-untouched" (.ok (0, expectedNoToken))
      (ConnectionIds.issue (ConnectionIds.empty 4) cidA none)
  , checkEq "token/15-refused"
      (.error .invalidTokenLength : Except ConnectionIdError (Nat × ConnectionIds))
      (ConnectionIds.issue m cidA (some tok15))
  , checkEq "token/15-state-nextSequence" 0 (ConnectionIds.nextSequence m)
  , checkEq "token/15-state-activeEntries" [] (ConnectionIds.activeEntries m)
  , checkEq "token/15-next-valid-no-token" (some (0, expectedNoToken))
      (issueAfterRefusal (ConnectionIds.issue m cidA (some tok15)) m cidA none)
  , checkEq "token/15-control-no-token" (.ok (0, expectedNoToken))
      (ConnectionIds.issue (ConnectionIds.empty 4) cidA none)
  , checkEq "token/15-control-16-byte" (.ok (0, expectedWithToken))
      (ConnectionIds.issue (ConnectionIds.empty 4) cidA (some tokA))
  , checkEq "token/17-refused"
      (.error .invalidTokenLength : Except ConnectionIdError (Nat × ConnectionIds))
      (ConnectionIds.issue m cidA (some tok17))
  , checkEq "token/17-state-activeCount" 0 (ConnectionIds.activeCount m)
  , checkEq "token/17-next-valid-control" (some (0, expectedWithToken))
      (issueAfterRefusal (ConnectionIds.issue m cidA (some tok17)) m cidA (some tokA))
  -- Valid CID-length controls at the 1 and 20 byte RFC 9000 §19.15 bounds.
  , checkEq "control/cid-length-1" (.ok (0, manager 1 4 [entry 0 cidC none .active]))
      (ConnectionIds.issue m cidC none)
  , checkEq "control/cid-length-20" (.ok (0, manager 1 4 [entry 0 cid20 none .active]))
      (ConnectionIds.issue m cid20 none)
  ]

/-- Duplicate connection IDs are refused across active and retired entries without consuming a
sequence, with a distinct CID accepted as a valid control in the same group. -/
private def duplicateRefusalCases : List CheckCase :=
  let mActive : ConnectionIds := manager 1 4 [entry 0 cidA none .active]
  let mRetired : ConnectionIds := manager 1 4 [entry 0 cidA none .retired]
  let expectedActiveFollow := manager 2 4
    [entry 0 cidA none .active, entry 1 cidB none .active]
  let expectedRetiredFollow := manager 2 4
    [entry 0 cidA none .retired, entry 1 cidB none .active]
  [ checkEq "duplicate/active-refused"
      (.error .duplicateConnectionId : Except ConnectionIdError (Nat × ConnectionIds))
      (ConnectionIds.issue mActive cidA none)
  , checkEq "duplicate/active-state-nextSequence" 1
      (ConnectionIds.nextSequence mActive)
  , checkEq "duplicate/active-state-activeEntries" [entry 0 cidA none .active]
      (ConnectionIds.activeEntries mActive)
  , checkEq "duplicate/active-next-valid-control" (some (1, expectedActiveFollow))
      (issueAfterRefusal (ConnectionIds.issue mActive cidA none) mActive cidB none)
  , checkEq "duplicate/active-control-distinct" (.ok (1, expectedActiveFollow))
      (ConnectionIds.issue mActive cidB none)
  , checkEq "duplicate/retired-refused"
      (.error .duplicateConnectionId : Except ConnectionIdError (Nat × ConnectionIds))
      (ConnectionIds.issue mRetired cidA none)
  , checkEq "duplicate/retired-state-nextSequence" 1
      (ConnectionIds.nextSequence mRetired)
  , checkEq "duplicate/retired-state-activeEntries" []
      (ConnectionIds.activeEntries mRetired)
  , checkEq "duplicate/retired-state-isRetired" true
      (ConnectionIds.isRetired mRetired 0)
  , checkEq "duplicate/retired-next-valid-control" (some (1, expectedRetiredFollow))
      (issueAfterRefusal (ConnectionIds.issue mRetired cidA none) mRetired cidB none)
  , checkEq "duplicate/retired-control-distinct" (.ok (1, expectedRetiredFollow))
      (ConnectionIds.issue mRetired cidB none)
  ]

/-- Active-entry limits refuse at zero and at capacity without consuming a sequence; retiring an
active entry frees a slot and the next issue takes the next sequence with expected entries. -/
private def limitRefusalCases : List CheckCase :=
  let mZero : ConnectionIds := ConnectionIds.empty 0
  [ checkEq "limit/zero-refused"
      (.error .activeLimitExceeded : Except ConnectionIdError (Nat × ConnectionIds))
      (ConnectionIds.issue mZero cidA none)
  , checkEq "limit/zero-state-nextSequence" 0 (ConnectionIds.nextSequence mZero)
  , checkEq "limit/zero-state-activeEntries" [] (ConnectionIds.activeEntries mZero)
  , checkEq "limit/zero-state-activeCount" 0 (ConnectionIds.activeCount mZero)
  , checkEq "limit/zero-repeated-refusal"
      (.error .activeLimitExceeded : Except ConnectionIdError (Nat × ConnectionIds))
      (ConnectionIds.issue mZero cidB none)
  , checkEq "limit/zero-control" (.ok (0, manager 1 1 [entry 0 cidA none .active]))
      (ConnectionIds.issue (ConnectionIds.empty 1) cidA none)
  ]
  ++
  match ConnectionIds.issue (ConnectionIds.empty 1) cidA none with
  | .error _ =>
    [ { label := "limit/capacity-setup-ok"
        passed := false
        detail := "expected ok, observed error" } ]
  | .ok (s0, mCapacity) =>
    let mOriginal : ConnectionIds := manager 1 1 [entry 0 cidA none .active]
    let expectedAfter := manager 2 1
      [entry 0 cidA none .retired, entry 1 cidB none .active]
    [ checkEq "limit/capacity-original" mOriginal mCapacity
    , checkEq "limit/capacity-refused"
        (.error .activeLimitExceeded : Except ConnectionIdError (Nat × ConnectionIds))
        (ConnectionIds.issue mCapacity cidB none)
    , checkEq "limit/capacity-state-preserved" mOriginal mCapacity
    , checkEq "limit/capacity-nextSequence-unchanged" (s0 + 1)
        (ConnectionIds.nextSequence mCapacity)
    , checkEq "limit/capacity-activeEntries" [entry s0 cidA none .active]
        (ConnectionIds.activeEntries mCapacity)
    , checkEq "limit/capacity-retire-frees-slot" (some (s0 + 1, expectedAfter))
        (retireThenIssueAfterRefusal
          (ConnectionIds.issue mCapacity cidB none) mCapacity 0 cidB)
    , checkEq "limit/capacity-control-untouched" (.ok (s0 + 1, expectedAfter))
        (retireThenIssue mOriginal 0 cidB)
    ]

/-- Sequence-space exhaustion at `nextSeq = 2^62` refuses with `.sequenceExhausted` and leaves
`nextSequence` unchanged, paired with the maximum valid sequence control at `nextSeq = 2^62 - 1`. -/
private def sequenceRefusalCases : List CheckCase :=
  let limit := ConnectionIds.sequenceLimit
  let mExhausted : ConnectionIds := manager limit 4 []
  [ checkEq "sequence/exhausted-refused"
      (.error .sequenceExhausted : Except ConnectionIdError (Nat × ConnectionIds))
      (ConnectionIds.issue mExhausted cidA none)
  , checkEq "sequence/exhausted-nextSequence-unchanged" limit
      (ConnectionIds.nextSequence mExhausted)
  , checkEq "sequence/exhausted-activeEntries-unchanged" []
      (ConnectionIds.activeEntries mExhausted)
  , checkEq "sequence/exhausted-activeCount-unchanged" 0
      (ConnectionIds.activeCount mExhausted)
  , checkEq "sequence/exhausted-repeated-refusal"
      (.error .sequenceExhausted : Except ConnectionIdError (Nat × ConnectionIds))
      (ConnectionIds.issue mExhausted cidB (some tokA))
  ]
  ++ maxSequenceCases

/-- Retire refusals for unknown and already-retired sequences leave the manager untouched, with an
active-sequence retirement control in the same group. -/
private def retireRefusalCases : List CheckCase :=
  let mActive : ConnectionIds := manager 1 4 [entry 0 cidA none .active]
  let mRetired : ConnectionIds := manager 1 4 [entry 0 cidA none .retired]
  [ checkEq "retire/unknown-refused"
      (.error .unknownSequence : Except ConnectionIdError ConnectionIds)
      (ConnectionIds.retire mActive 5)
  , checkEq "retire/unknown-state-nextSequence" 1 (ConnectionIds.nextSequence mActive)
  , checkEq "retire/unknown-state-activeEntries" [entry 0 cidA none .active]
      (ConnectionIds.activeEntries mActive)
  , checkEq "retire/unknown-control-active-retire"
      (.ok (manager 1 4 [entry 0 cidA none .retired]))
      (match ConnectionIds.retire mActive 5 with
       | .error _ => ConnectionIds.retire mActive 0
       | .ok _ => .error .unknownSequence)
  , checkEq "retire/unknown-control-untouched"
      (.ok (manager 1 4 [entry 0 cidA none .retired]))
      (ConnectionIds.retire (manager 1 4 [entry 0 cidA none .active]) 0)
  , checkEq "retire/unknown-on-empty"
      (.error .unknownSequence : Except ConnectionIdError ConnectionIds)
      (ConnectionIds.retire (ConnectionIds.empty 4) 0)
  , checkEq "retire/already-retired-refused"
      (.error .alreadyRetired : Except ConnectionIdError ConnectionIds)
      (ConnectionIds.retire mRetired 0)
  , checkEq "retire/already-retired-state-nextSequence" 1
      (ConnectionIds.nextSequence mRetired)
  , checkEq "retire/already-retired-state-activeEntries" []
      (ConnectionIds.activeEntries mRetired)
  , checkEq "retire/already-retired-state-isRetired" true
      (ConnectionIds.isRetired mRetired 0)
  , checkEq "retire/control-active-retire-succeeds"
      (.ok (manager 1 4 [entry 0 cidA none .retired]))
      (ConnectionIds.retire mActive 0)
  ]
  ++
  match ConnectionIds.retire (manager 2 4
      [entry 0 cidA none .active, entry 1 cidB none .active]) 0 with
  | .error _ =>
    [ { label := "retire/mixed-setup-ok"
        passed := false
        detail := "expected ok, observed error" } ]
  | .ok mMixed =>
    let mOriginal : ConnectionIds :=
      manager 2 4 [entry 0 cidA none .retired, entry 1 cidB none .active]
    let expectedAfterControl : ConnectionIds :=
      manager 2 4 [entry 0 cidA none .retired, entry 1 cidB none .retired]
    [ checkEq "retire/already-retired-original" mOriginal mMixed
    , checkEq "retire/already-retired-refused-mixed"
        (.error .alreadyRetired : Except ConnectionIdError ConnectionIds)
        (ConnectionIds.retire mMixed 0)
    , checkEq "retire/already-retired-state-preserved" mOriginal mMixed
    , checkEq "retire/already-retired-nextSequence-unchanged" 2
        (ConnectionIds.nextSequence mMixed)
    , checkEq "retire/already-retired-activeEntries" [entry 1 cidB none .active]
        (ConnectionIds.activeEntries mMixed)
    , checkEq "retire/already-retired-control-active-retire" (some expectedAfterControl)
        (match ConnectionIds.retire mMixed 0 with
         | .error _ =>
             match ConnectionIds.retire mMixed 1 with
             | .ok result => some result
             | .error _ => none
         | .ok _ => none)
    , checkEq "retire/already-retired-control-untouched" (.ok expectedAfterControl)
        (ConnectionIds.retire mOriginal 1)
    ]

/-- A stateless-reset token already issued to an active or retired entry is refused for any
distinct connection ID with `.error .duplicateStatelessResetToken`, without consuming a sequence
or an active slot, paired with distinct-token and tokenless valid controls in the same group. -/
private def duplicateTokenRefusalCases : List CheckCase :=
  let mActive : ConnectionIds := manager 1 4 [entry 0 cidA (some tokA) .active]
  let expectedActiveDistinct := manager 2 4
    [entry 0 cidA (some tokA) .active, entry 1 cidB (some tokB) .active]
  let expectedActiveTokenless := manager 2 4
    [entry 0 cidA (some tokA) .active, entry 1 cidB none .active]
  let mRetired : ConnectionIds := manager 1 4 [entry 0 cidA (some tokA) .retired]
  let expectedRetiredDistinct := manager 2 4
    [entry 0 cidA (some tokA) .retired, entry 1 cidB (some tokB) .active]
  let expectedRetiredTokenless := manager 2 4
    [entry 0 cidA (some tokA) .retired, entry 1 cidB none .active]
  [ checkEq "duplicate-token/active-refused"
      (.error .duplicateStatelessResetToken : Except ConnectionIdError (Nat × ConnectionIds))
      (ConnectionIds.issue mActive cidB (some tokA))
  , checkEq "duplicate-token/active-state-nextSequence" 1
      (ConnectionIds.nextSequence mActive)
  , checkEq "duplicate-token/active-state-activeEntries"
      [entry 0 cidA (some tokA) .active]
      (ConnectionIds.activeEntries mActive)
  , checkEq "duplicate-token/active-state-activeCount" 1
      (ConnectionIds.activeCount mActive)
  , checkEq "duplicate-token/active-state-entries"
      [entry 0 cidA (some tokA) .active] mActive.entries
  , checkEq "duplicate-token/active-repeated-refused"
      (.error .duplicateStatelessResetToken : Except ConnectionIdError (Nat × ConnectionIds))
      (ConnectionIds.issue mActive cidC (some tokA))
  , checkEq "duplicate-token/active-next-valid-distinct-token"
      (some (1, expectedActiveDistinct))
      (issueAfterRefusal (ConnectionIds.issue mActive cidB (some tokA))
        mActive cidB (some tokB))
  , checkEq "duplicate-token/active-control-distinct-token"
      (.ok (1, expectedActiveDistinct))
      (ConnectionIds.issue mActive cidB (some tokB))
  , checkEq "duplicate-token/active-control-tokenless"
      (.ok (1, expectedActiveTokenless))
      (ConnectionIds.issue mActive cidB none)
  , checkEq "duplicate-token/retired-refused"
      (.error .duplicateStatelessResetToken : Except ConnectionIdError (Nat × ConnectionIds))
      (ConnectionIds.issue mRetired cidB (some tokA))
  , checkEq "duplicate-token/retired-state-nextSequence" 1
      (ConnectionIds.nextSequence mRetired)
  , checkEq "duplicate-token/retired-state-activeEntries" []
      (ConnectionIds.activeEntries mRetired)
  , checkEq "duplicate-token/retired-state-activeCount" 0
      (ConnectionIds.activeCount mRetired)
  , checkEq "duplicate-token/retired-state-isRetired" true
      (ConnectionIds.isRetired mRetired 0)
  , checkEq "duplicate-token/retired-state-entries"
      [entry 0 cidA (some tokA) .retired] mRetired.entries
  , checkEq "duplicate-token/retired-repeated-refused"
      (.error .duplicateStatelessResetToken : Except ConnectionIdError (Nat × ConnectionIds))
      (ConnectionIds.issue mRetired cidC (some tokA))
  , checkEq "duplicate-token/retired-next-valid-distinct-token"
      (some (1, expectedRetiredDistinct))
      (issueAfterRefusal (ConnectionIds.issue mRetired cidB (some tokA))
        mRetired cidB (some tokB))
  , checkEq "duplicate-token/retired-control-distinct-token"
      (.ok (1, expectedRetiredDistinct))
      (ConnectionIds.issue mRetired cidB (some tokB))
  , checkEq "duplicate-token/retired-control-tokenless"
      (.ok (1, expectedRetiredTokenless))
      (ConnectionIds.issue mRetired cidB none)
  ]

/-- Issuing a connection ID with a stateless-reset token already issued to an active or retired
entry returns `.error .duplicateStatelessResetToken` without mutating the manager or consuming a
sequence, while the original active binding stays valid until retirement, retired tokens stay
unavailable for reset lookup, and distinct-token and tokenless issues succeed. -/
def tokenReuseCases : List CheckCase :=
  match ConnectionIds.issue (ConnectionIds.empty 4) cidA (some tokA) with
  | .error _ =>
    [ { label := "token-reuse/setup-active-ok"
        passed := false
        detail := "expected ok, observed error" } ]
  | .ok (s0, mActive) =>
    let e0Active := entry s0 cidA (some tokA) .active
    let expectedActive := manager (s0 + 1) 4 [e0Active]
    let expectedActiveDistinct := manager (s0 + 2) 4
      [e0Active, entry (s0 + 1) cidB (some tokB) .active]
    let expectedActiveTokenless := manager (s0 + 2) 4
      [e0Active, entry (s0 + 1) cidB none .active]
    let activeDuplicate := ConnectionIds.issue mActive cidB (some tokA)
    let activeTokenless := ConnectionIds.issue mActive cidB none
    let repeatedTokenlessCases : List CheckCase :=
      match activeTokenless with
      | .error _ =>
        [ { label := "token-reuse/active-tokenless-setup-ok"
            passed := false
            detail := "expected ok, observed error" } ]
      | .ok (s1, mTokenless) =>
        [ checkEq "active-owner/repeated-tokenless-accepted"
            (.ok (s1 + 1, manager (s1 + 2) 4
              [e0Active, entry s1 cidB none .active,
               entry (s1 + 1) cidC none .active]))
            (ConnectionIds.issue mTokenless cidC none)
        ]
    let retiredCases : List CheckCase :=
      match ConnectionIds.retire mActive s0 with
      | .error _ =>
        [ { label := "token-reuse/retire-owner-ok"
            passed := false
            detail := "expected ok, observed error" } ]
      | .ok mRetired =>
        let e0Retired := entry s0 cidA (some tokA) .retired
        let expectedRetired := manager (s0 + 1) 4 [e0Retired]
        let expectedRetiredDistinct := manager (s0 + 2) 4
          [e0Retired, entry (s0 + 1) cidB (some tokB) .active]
        let expectedRetiredTokenless := manager (s0 + 2) 4
          [e0Retired, entry (s0 + 1) cidB none .active]
        let retiredDuplicate := ConnectionIds.issue mRetired cidB (some tokA)
        [ checkEq "retired-owner/retire-retains-token" (.ok expectedRetired)
            (ConnectionIds.retire mActive s0)
        , checkEq "retired-owner/state-preserved" expectedRetired mRetired
        , checkEq "retired-owner/resetTokenOf-none" (none : Option Bytes)
            (ConnectionIds.resetTokenOf mRetired s0)
        , checkEq "retired-owner/lookupResetToken-none"
            (none : Option ConnectionIdEntry)
            (ConnectionIds.lookupResetToken mRetired tokA)
        , checkEq "retired-owner/public-entry-token-retained"
            [e0Retired] mRetired.entries
        , checkEq "retired-owner/duplicate-refused"
            (.error .duplicateStatelessResetToken :
              Except ConnectionIdError (Nat × ConnectionIds))
            retiredDuplicate
        , checkEq "retired-owner/nextSequence-unchanged" (s0 + 1)
            (ConnectionIds.nextSequence mRetired)
        , checkEq "retired-owner/activeEntries-unchanged" []
            (ConnectionIds.activeEntries mRetired)
        , checkEq "retired-owner/activeCount-unchanged" 0
            (ConnectionIds.activeCount mRetired)
        , checkEq "retired-owner/repeated-duplicate-refused"
            (.error .duplicateStatelessResetToken :
              Except ConnectionIdError (Nat × ConnectionIds))
            (ConnectionIds.issue mRetired cidC (some tokA))
        , checkEq "retired-owner/next-valid-distinct-token"
            (some (s0 + 1, expectedRetiredDistinct))
            (issueAfterRefusal retiredDuplicate mRetired cidB (some tokB))
        , checkEq "retired-owner/control-distinct-token"
            (.ok (s0 + 1, expectedRetiredDistinct))
            (ConnectionIds.issue mRetired cidB (some tokB))
        , checkEq "retired-owner/control-tokenless"
            (.ok (s0 + 1, expectedRetiredTokenless))
            (ConnectionIds.issue mRetired cidB none)
        ]
    [ checkEq "active-owner/duplicate-refused"
        (.error .duplicateStatelessResetToken :
          Except ConnectionIdError (Nat × ConnectionIds))
        activeDuplicate
    , checkEq "active-owner/state-preserved" expectedActive mActive
    , checkEq "active-owner/nextSequence-unchanged" (s0 + 1)
        (ConnectionIds.nextSequence mActive)
    , checkEq "active-owner/activeEntries-unchanged" [e0Active]
        (ConnectionIds.activeEntries mActive)
    , checkEq "active-owner/activeCount-unchanged" 1
        (ConnectionIds.activeCount mActive)
    , checkEq "active-owner/token-still-bound" (some tokA)
        (ConnectionIds.resetTokenOf mActive s0)
    , checkEq "active-owner/token-lookup-still-bound" (some e0Active)
        (ConnectionIds.lookupResetToken mActive tokA)
    , checkEq "active-owner/repeated-duplicate-refused"
        (.error .duplicateStatelessResetToken :
          Except ConnectionIdError (Nat × ConnectionIds))
        (ConnectionIds.issue mActive cidC (some tokA))
    , checkEq "active-owner/next-valid-distinct-token"
        (some (s0 + 1, expectedActiveDistinct))
        (issueAfterRefusal activeDuplicate mActive cidB (some tokB))
    , checkEq "active-owner/control-distinct-token"
        (.ok (s0 + 1, expectedActiveDistinct))
        (ConnectionIds.issue mActive cidB (some tokB))
    , checkEq "active-owner/control-tokenless"
        (.ok (s0 + 1, expectedActiveTokenless))
        activeTokenless
    ]
    ++ repeatedTokenlessCases
    ++ retiredCases

/-- Every refusal returns its exact typed error without connection-ID or token bytes, leaves the
manager state untouched, and is paired with a valid control in the same group. -/
def refusalCases : List CheckCase :=
  shapeRefusalCases ++ duplicateRefusalCases ++ duplicateTokenRefusalCases
    ++ limitRefusalCases ++ sequenceRefusalCases ++ retireRefusalCases

def groups : List CheckGroup :=
  [ { name := "contract/connection-ids/issue", cases := issueCases }
  , { name := "contract/connection-ids/sequence", cases := sequenceCases }
  , { name := "contract/connection-ids/retire", cases := retireCases }
  , { name := "contract/connection-ids/routing", cases := routingCases }
  , { name := "contract/connection-ids/reset-token", cases := resetTokenCases }
  , { name := "contract/connection-ids/token-reuse", cases := tokenReuseCases }
  , { name := "contract/connection-ids/refusals", cases := refusalCases }
  ]

end ConnectionIds
end Contracts
end QuicCheck
