import Quic
import QuicCheck.Check

/-!
# Connection-ID manager check vectors

Check vectors for `Quic.Connection.Ids`: issue with unique strictly increasing sequence numbers
and explicit CID/token bytes, RFC 9000 §19.15 CID length and §10.3 token length bounds, duplicate
CID refusal across active and retired entries, RFC 9000 §10.3 stateless-reset-token non-reuse
across active and retired entries, retirement terminality with retained issued token history,
active routing and active-only stateless-reset token lookup, active-limit and sequence-space
exhaustion, refused transitions leaving the manager unchanged, and valid controls in the same
runs.
-/

namespace QuicCheck
namespace Vectors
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
private def tok15 : Bytes := tokA.take 15
private def tok17 : Bytes := tokA ++ [0x10]

private def emptyManager (activeLimit : Nat) : ConnectionIds :=
  ConnectionIds.empty activeLimit

private def m0 : ConnectionIds :=
  manager 1 4 [entry 0 cidA none .active]

private def m0Token : ConnectionIds :=
  manager 1 4 [entry 0 cidA (some tokA) .active]

private def m1 : ConnectionIds :=
  manager 2 4 [entry 0 cidA none .active, entry 1 cidB (some tokA) .active]

private def mRetired : ConnectionIds :=
  manager 1 4 [entry 0 cidA none .retired]

private def m0TokenRetired : ConnectionIds :=
  manager 1 4 [entry 0 cidA (some tokA) .retired]

private def m1FirstRetired : ConnectionIds :=
  manager 2 4 [entry 0 cidA none .retired, entry 1 cidB (some tokA) .active]

private def issueAfterRefusal (r : Except ConnectionIdError (Nat × ConnectionIds))
    (m : ConnectionIds) (cid : Bytes) (token : Option Bytes) :
    Option (Nat × ConnectionIds) :=
  match r with
  | .error _ =>
      match ConnectionIds.issue m cid token with
      | .ok result => some result
      | .error _ => none
  | .ok _ => none

/-- Issue assigns strictly increasing sequence numbers from zero and records explicit CID/token
bytes; valid controls at both CID length bounds succeed. -/
def issueCases : List CheckCase :=
  [ checkEq "first/no-token" (.ok (0, m0))
      (ConnectionIds.issue (emptyManager 4) cidA none)
  , checkEq "first/with-token" (.ok (0, m0Token))
      (ConnectionIds.issue (emptyManager 4) cidA (some tokA))
  , checkEq "first/default-token-none" (.ok (0, m0))
      (ConnectionIds.issue (emptyManager 4) cidA)
  , checkEq "second/after-first" (.ok (1, m1))
      (ConnectionIds.issue m0 cidB (some tokA))
  , checkEq "third/monotone" (.ok (2, manager 3 4
      [entry 0 cidA none .active, entry 1 cidB (some tokA) .active,
       entry 2 cidC none .active]))
      (ConnectionIds.issue m1 cidC none)
  , checkEq "nextSequence/after-two" 2 (ConnectionIds.nextSequence m1)
  , checkEq "activeCount/after-two" 2 (ConnectionIds.activeCount m1)
  , checkEq "activeEntries/after-two"
      [entry 0 cidA none .active, entry 1 cidB (some tokA) .active]
      (ConnectionIds.activeEntries m1)
  , checkEq "isRetired/active" false (ConnectionIds.isRetired m1 0)
  , checkEq "isRetired/unknown" false (ConnectionIds.isRetired m1 7)
  -- Valid CID length controls at the 1..20 byte RFC 9000 §19.15 bounds.
  , checkEq "control/cid-length-1" (.ok (0, manager 1 4 [entry 0 cidC none .active]))
      (ConnectionIds.issue (emptyManager 4) cidC none)
  , checkEq "control/cid-length-20" (.ok (0, manager 1 4 [entry 0 cid20 none .active]))
      (ConnectionIds.issue (emptyManager 4) cid20 none)
  , checkEq "sequenceLimit/value" 4611686018427387904 ConnectionIds.sequenceLimit
  ]

/-- Sequence numbers are strictly increasing, never reused after retirement, and a refused issue
does not consume one. -/
def sequenceCases : List CheckCase :=
  [ checkEq "chain/three-issues"
      ((.ok ([0, 1, 2], manager 3 4
        [entry 0 cidA none .active, entry 1 cidB none .active,
         entry 2 cidC none .active])) : Except ConnectionIdError (List Nat × ConnectionIds))
      (match ConnectionIds.issue (emptyManager 4) cidA with
       | .ok (s0, m1') =>
           match ConnectionIds.issue m1' cidB with
           | .ok (s1, m2') =>
               match ConnectionIds.issue m2' cidC with
               | .ok (s2, m3') => .ok ([s0, s1, s2], m3')
               | .error e => .error e
           | .error e => .error e
       | .error e => .error e)
  , checkEq "retired-sequence-not-reused"
      ((.ok (3, manager 4 4
        [entry 0 cidA none .active, entry 1 cidB none .retired,
         entry 2 cidC none .active, entry 3 cidD none .active])) :
        Except ConnectionIdError (Nat × ConnectionIds))
      (match ConnectionIds.retire (manager 3 4
          [entry 0 cidA none .active, entry 1 cidB none .active,
           entry 2 cidC none .active]) 1 with
       | .ok m' => ConnectionIds.issue m' cidD none
       | .error e => .error e)
  , checkEq "retire-keeps-next-sequence" 1 (ConnectionIds.nextSequence mRetired)
  , checkEq "control/next-sequence-after-two-issues" 2 (ConnectionIds.nextSequence m1)
  ]

/-- Retirement is terminal per sequence, marks the entry retired while retaining its issued
stateless-reset token value as history, makes the token unavailable to active-only reset lookup
and routing, preserves other entries, and refuses unknown or already-retired sequences. -/
def retireCases : List CheckCase :=
  [ checkEq "active-with-token" (.ok m0TokenRetired)
      (ConnectionIds.retire m0Token 0)
  , checkEq "active-with-token/entry-token-retained"
      [entry 0 cidA (some tokA) .retired] m0TokenRetired.entries
  , checkEq "active-with-token/resetTokenOf-none" (none : Option Bytes)
      (ConnectionIds.resetTokenOf m0TokenRetired 0)
  , checkEq "active-with-token/lookupResetToken-none"
      (none : Option ConnectionIdEntry)
      (ConnectionIds.lookupResetToken m0TokenRetired tokA)
  , checkEq "active-with-token/route-none" (none : Option ConnectionIdEntry)
      (ConnectionIds.route m0TokenRetired cidA)
  , checkEq "active-without-token" (.ok mRetired)
      (ConnectionIds.retire m0 0)
  , checkEq "first-preserves-second" (.ok m1FirstRetired)
      (ConnectionIds.retire m1 0)
  , checkEq "second-retains-token" (.ok (manager 2 4
      [entry 0 cidA none .active, entry 1 cidB (some tokA) .retired]))
      (ConnectionIds.retire m1 1)
  , checkEq "second-retained-token-unavailable" (none : Option ConnectionIdEntry)
      (match ConnectionIds.retire m1 1 with
       | .ok m' => ConnectionIds.lookupResetToken m' tokA
       | .error _ => some (entry 1 cidB (some tokA) .active))
  , checkEq "activeCount/after-retire" 0 (ConnectionIds.activeCount mRetired)
  , checkEq "activeEntries/after-retire" [] (ConnectionIds.activeEntries mRetired)
  , checkEq "isRetired/retired" true (ConnectionIds.isRetired mRetired 0)
  , checkEq "unknown/on-nonempty" (.error .unknownSequence)
      (ConnectionIds.retire m1 5)
  , checkEq "unknown/on-empty" (.error .unknownSequence)
      (ConnectionIds.retire (emptyManager 4) 0)
  , checkEq "already-retired" (.error .alreadyRetired)
      (ConnectionIds.retire mRetired 0)
  , checkEq "retire-twice-refused" (.error .alreadyRetired)
      (match ConnectionIds.retire m0 0 with
       | .ok m' => ConnectionIds.retire m' 0
       | .error e => .error e)
  -- Valid control: the other active sequence can still be retired after the first is retired.
  , checkEq "control/retire-remaining" (.ok (manager 2 4
      [entry 0 cidA none .retired, entry 1 cidB (some tokA) .retired]))
      (ConnectionIds.retire m1FirstRetired 1)
  ]

/-- Active routing resolves only active issued CIDs; stateless-reset tokens bind to active entries
and are unavailable after retirement. -/
def routingCases : List CheckCase :=
  [ checkEq "route/first" (some (entry 0 cidA none .active))
      (ConnectionIds.route m1 cidA)
  , checkEq "route/second" (some (entry 1 cidB (some tokA) .active))
      (ConnectionIds.route m1 cidB)
  , checkEq "route/unknown-cid" none (ConnectionIds.route m1 cidC)
  , checkEq "route/empty-cid" none (ConnectionIds.route m1 cidEmpty)
  , checkEq "route/retired-cid" none (ConnectionIds.route mRetired cidA)
  , checkEq "route/other-active-after-retire" (some (entry 1 cidB (some tokA) .active))
      (ConnectionIds.route m1FirstRetired cidB)
  , checkEq "resetTokenOf/active-bound" (some tokA)
      (ConnectionIds.resetTokenOf m1 1)
  , checkEq "resetTokenOf/active-without-token" none
      (ConnectionIds.resetTokenOf m1 0)
  , checkEq "resetTokenOf/unknown-sequence" none
      (ConnectionIds.resetTokenOf m1 9)
  , checkEq "resetTokenOf/retired" none
      (ConnectionIds.resetTokenOf mRetired 0)
  , checkEq "lookupResetToken/active" (some (entry 1 cidB (some tokA) .active))
      (ConnectionIds.lookupResetToken m1 tokA)
  , checkEq "lookupResetToken/unknown-token" none
      (ConnectionIds.lookupResetToken m1 tokB)
  , checkEq "lookupResetToken/after-retirement" (none : Option ConnectionIdEntry)
      (match ConnectionIds.retire m1 1 with
       | .ok m' => ConnectionIds.lookupResetToken m' tokA
       | .error _ => some (entry 0 cidA none .active))
  , checkEq "resetTokenOf/after-retirement" (none : Option Bytes)
      (match ConnectionIds.retire m1 1 with
       | .ok m' => ConnectionIds.resetTokenOf m' 1
       | .error _ => some tokA)
  -- Valid control: retiring the other entry leaves the token bound to its active entry.
  , checkEq "control/token-remains-after-other-retire"
      (some (entry 1 cidB (some tokA) .active))
      (ConnectionIds.lookupResetToken m1FirstRetired tokA)
  ]

/-- A stateless-reset token already issued to an active or retired entry is refused for a
distinct CID with `.duplicateStatelessResetToken` without mutating state or consuming a
sequence, with distinct-token, tokenless and repeated-tokenless valid controls. -/
def tokenReuseCases : List CheckCase :=
  let expectedActiveDistinct := manager 2 4
    [entry 0 cidA (some tokA) .active, entry 1 cidB (some tokB) .active]
  let expectedActiveTokenless := manager 2 4
    [entry 0 cidA (some tokA) .active, entry 1 cidB none .active]
  let expectedRetiredDistinct := manager 2 4
    [entry 0 cidA (some tokA) .retired, entry 1 cidB (some tokB) .active]
  let expectedRetiredTokenless := manager 2 4
    [entry 0 cidA (some tokA) .retired, entry 1 cidB none .active]
  [ checkEq "active-owner/refused"
      (.error .duplicateStatelessResetToken :
        Except ConnectionIdError (Nat × ConnectionIds))
      (ConnectionIds.issue m0Token cidB (some tokA))
  , checkEq "active-owner/repeated-refused"
      (.error .duplicateStatelessResetToken :
        Except ConnectionIdError (Nat × ConnectionIds))
      (ConnectionIds.issue m0Token cidC (some tokA))
  , checkEq "active-owner/nextSequence-unchanged" 1
      (ConnectionIds.nextSequence m0Token)
  , checkEq "active-owner/token-still-bound" (some tokA)
      (ConnectionIds.resetTokenOf m0Token 0)
  , checkEq "active-owner/lookup-still-bound"
      (some (entry 0 cidA (some tokA) .active))
      (ConnectionIds.lookupResetToken m0Token tokA)
  , checkEq "active-owner/next-valid-distinct-token"
      (some (1, expectedActiveDistinct))
      (issueAfterRefusal (ConnectionIds.issue m0Token cidB (some tokA))
        m0Token cidB (some tokB))
  , checkEq "active-owner/control-distinct-token"
      (.ok (1, expectedActiveDistinct))
      (ConnectionIds.issue m0Token cidB (some tokB))
  , checkEq "active-owner/control-tokenless"
      (.ok (1, expectedActiveTokenless))
      (ConnectionIds.issue m0Token cidB none)
  , checkEq "active-owner/repeated-tokenless"
      (.ok (2, manager 3 4
        [entry 0 cidA (some tokA) .active, entry 1 cidB none .active,
         entry 2 cidC none .active]))
      (match ConnectionIds.issue m0Token cidB none with
       | .ok (_, m') => ConnectionIds.issue m' cidC none
       | .error e => .error e)
  , checkEq "retired-owner/retire-keeps-token" (.ok m0TokenRetired)
      (ConnectionIds.retire m0Token 0)
  , checkEq "retired-owner/refused"
      (.error .duplicateStatelessResetToken :
        Except ConnectionIdError (Nat × ConnectionIds))
      (ConnectionIds.issue m0TokenRetired cidB (some tokA))
  , checkEq "retired-owner/repeated-refused"
      (.error .duplicateStatelessResetToken :
        Except ConnectionIdError (Nat × ConnectionIds))
      (ConnectionIds.issue m0TokenRetired cidC (some tokA))
  , checkEq "retired-owner/nextSequence-unchanged" 1
      (ConnectionIds.nextSequence m0TokenRetired)
  , checkEq "retired-owner/retired-token-retained"
      [entry 0 cidA (some tokA) .retired] m0TokenRetired.entries
  , checkEq "retired-owner/resetTokenOf-none" (none : Option Bytes)
      (ConnectionIds.resetTokenOf m0TokenRetired 0)
  , checkEq "retired-owner/lookupResetToken-none"
      (none : Option ConnectionIdEntry)
      (ConnectionIds.lookupResetToken m0TokenRetired tokA)
  , checkEq "retired-owner/next-valid-distinct-token"
      (some (1, expectedRetiredDistinct))
      (issueAfterRefusal (ConnectionIds.issue m0TokenRetired cidB (some tokA))
        m0TokenRetired cidB (some tokB))
  , checkEq "retired-owner/control-distinct-token"
      (.ok (1, expectedRetiredDistinct))
      (ConnectionIds.issue m0TokenRetired cidB (some tokB))
  , checkEq "retired-owner/control-tokenless"
      (.ok (1, expectedRetiredTokenless))
      (ConnectionIds.issue m0TokenRetired cidB none)
  , checkEq "retired-owner/repeated-tokenless"
      (.ok (2, manager 3 4
        [entry 0 cidA (some tokA) .retired, entry 1 cidB none .active,
         entry 2 cidC none .active]))
      (match ConnectionIds.issue m0TokenRetired cidB none with
       | .ok (_, m') => ConnectionIds.issue m' cidC none
       | .error e => .error e)
  ]

/-- Typed refusals for invalid CID/token shape, duplicate CID, unknown and retired sequences, and
exhausted active-entry and sequence limits; valid controls accompany every refusal class. -/
def refusalCases : List CheckCase :=
  [ -- CID shape: empty and 21 bytes are refused; lengths 1 and 20 succeed in issueCases.
    checkEq "cid/empty" (.error .invalidCidLength)
      (ConnectionIds.issue (emptyManager 4) cidEmpty none)
  , checkEq "cid/21-bytes" (.error .invalidCidLength)
      (ConnectionIds.issue (emptyManager 4) cid21 none)
  , -- Token shape: 15 and 17 bytes are refused; none and 16 bytes succeed in issueCases.
    checkEq "token/15-bytes" (.error .invalidTokenLength)
      (ConnectionIds.issue (emptyManager 4) cidA (some tok15))
  , checkEq "token/17-bytes" (.error .invalidTokenLength)
      (ConnectionIds.issue (emptyManager 4) cidA (some tok17))
  , -- Duplicate CID: active entries and retired entries both keep their CID reserved.
    checkEq "duplicate/active" (.error .duplicateConnectionId)
      (ConnectionIds.issue m0 cidA none)
  , checkEq "duplicate/active-other-token" (.error .duplicateConnectionId)
      (ConnectionIds.issue m0 cidA (some tokB))
  , checkEq "duplicate/retired" (.error .duplicateConnectionId)
      (ConnectionIds.issue mRetired cidA none)
  , checkEq "control/distinct-cid-accepted" (.ok (1, m1))
      (ConnectionIds.issue m0 cidB (some tokA))
  , -- Active-entry limit, and a retirement freeing a slot for a new CID.
    checkEq "limit/zero" (.error .activeLimitExceeded)
      (ConnectionIds.issue (emptyManager 0) cidA none)
  , checkEq "limit/at-capacity" (.error .activeLimitExceeded)
      (ConnectionIds.issue (manager 1 1 [entry 0 cidA none .active]) cidB none)
  , checkEq "limit/retire-frees-slot" (.ok (1, manager 2 1
      [entry 0 cidA none .retired, entry 1 cidB none .active]))
      (match ConnectionIds.retire (manager 1 1 [entry 0 cidA none .active]) 0 with
       | .ok m' => ConnectionIds.issue m' cidB none
       | .error e => .error e)
  , -- Sequence exhaustion at 2^62, with the maximum valid sequence as control.
    checkEq "sequence/exhausted" (.error .sequenceExhausted)
      (ConnectionIds.issue (manager 4611686018427387904 4 []) cidA none)
  , checkEq "control/max-sequence" (.ok (4611686018427387903, manager 4611686018427387904 4
      [entry 4611686018427387903 cidA none .active]))
      (ConnectionIds.issue (manager 4611686018427387903 4 []) cidA none)
  , checkEq "sequence/exhausted-after-max" (.error .sequenceExhausted)
      (ConnectionIds.issue (manager 4611686018427387904 4
        [entry 4611686018427387903 cidA none .active]) cidB none)
  , checkEq "sequence/exhausted-keeps-next" 4611686018427387904
      (ConnectionIds.nextSequence (manager 4611686018427387904 4 []))
  , -- Refused issues leave the manager unchanged: the next valid issue gets the same sequence.
    checkEq "state/invalid-token-keeps-sequence" (some (1, m1))
      (issueAfterRefusal (ConnectionIds.issue m0 cidB (some tok15)) m0 cidB (some tokA))
  , checkEq "state/duplicate-keeps-sequence" (some (1, manager 2 4
      [entry 0 cidA none .active, entry 1 cidB none .active]))
      (issueAfterRefusal (ConnectionIds.issue m0 cidA none) m0 cidB none)
  , checkEq "state/active-limit-keeps-sequence" (some (1, manager 2 1
      [entry 0 cidA none .retired, entry 1 cidB none .active]))
      (issueAfterRefusal
        (ConnectionIds.issue (manager 1 1 [entry 0 cidA none .active]) cidB none)
        (match ConnectionIds.retire (manager 1 1 [entry 0 cidA none .active]) 0 with
         | .ok m' => m'
         | .error _ => manager 1 1 [])
        cidB none)
  ]

def groups : List CheckGroup :=
  [ { name := "connectionids/issue", cases := issueCases }
  , { name := "connectionids/sequence", cases := sequenceCases }
  , { name := "connectionids/retire", cases := retireCases }
  , { name := "connectionids/routing", cases := routingCases }
  , { name := "connectionids/token-reuse", cases := tokenReuseCases }
  , { name := "connectionids/refusals", cases := refusalCases }
  ]

end ConnectionIds
end Vectors
end QuicCheck
