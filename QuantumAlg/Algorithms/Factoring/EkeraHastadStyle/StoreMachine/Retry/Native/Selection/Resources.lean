/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Selection.Tail
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Selection.Program
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Space
import all QuantumAlg.Components.Classical.FirstAccepted.Direct.Optional.Resources

/-!
# Independent native budgets for the chain and actual final selection

Every requested batch is charged through its existing actual chain envelope.
The final tail pays every optional unpack and selection copy and one pack.
Only the selected optional word remains allocated; three lexical cells add
one classical scratch peak. Quantum capacity is independent of batch count.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeRetrySelection

open Execution ShortDLP.CompiledMAU
open ClassicalRoutines.FirstAccepted.Direct

noncomputable section

/-- The entire actual chain precedes the independent final selection ledger. -/
def eventEnvelope (N count : Nat) : ResourcePool RuntimeRound.model :=
  NativeRetryChain.eventEnvelope N count + selectionEnvelope N (count + 1)

/-- All batch dependencies precede optional unpack, direct selection and final packing. -/
def depthBound (N count : Nat) : Nat :=
  NativeRetryChain.depthBound N count + (3 * (count + 1) + 1)

/-- Every actual chain cell and the single selected output remain live at completion. -/
def retainedSpace (N count : Nat) : SpacePool .quantum :=
  NativeRetryChain.retainedSpace N count + outputSpace N

/-- Sequential peaks retain the chain cells and charge final selection scratch only once. -/
def additionalSpace (N count : Nat) : SpacePool .quantum :=
  SpacePool.max (NativeRetryChain.additionalSpace N count)
    (NativeRetryChain.retainedSpace N count + tailAdditionalSpace N)

/-- The complete quantum peak allowance is independent of the number of later batches. -/
lemma additionalSpace_quantum (N count : Nat) (dimension : ℕ+) :
    additionalSpace N count (.quantumSystems dimension) =
      additionalSpace N 0 (.quantumSystems dimension) := by
  simp only [additionalSpace, SpacePool.max, Pi.add_apply,
    NativeRetryChain.additionalSpace_quantum, NativeRetryChain.retainedSpace_quantum]

private lemma sequence_pool {pre middle post : RuntimeCtx .quantum}
    (first : Circuit RuntimeRound.model pre middle)
    (second : Circuit RuntimeRound.model middle post)
    (path : (Circuit.seq first second).Path) :
    (Circuit.seq first second).resourcePool path =
      first.resourcePool path.1 + second.resourcePool path.2 :=
  ResourcePool.ofList_append _ _

variable {source : RuntimeCtx .quantum} {N length : Nat}

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])

/-- Every actual full path pays for the same chain and every final selection instruction. -/
lemma code_pool_le (input : Input N) (count : Nat)
    (path : (code base noQuantum input count).Path) :
    (code base noQuantum input count).resourcePool path ≤ eventEnvelope N count :=
  (sequence_pool (NativeRetryChain.code base noQuantum input count)
    (tail (NativeRetryChain.resultRefs base noQuantum N count)) path).le.trans
      (add_le_add (NativeRetryChain.code_pool_le base noQuantum input count path.1)
        (tail_pool_le _ path.2))

/-- The independent combined ledger bounds the event count of that same complete path. -/
lemma code_eventCount_le (input : Input N) (count : Nat)
    (path : (code base noQuantum input count).Path) :
    ((code base noQuantum input count).eventTrace path).length ≤ (eventEnvelope N count).card :=
  Multiset.card_le_card (code_pool_le base noQuantum input count path)

/-- The full actual dependency chain includes selection after every requested batch. -/
lemma code_depth_le (input : Input N) (count : Nat)
    (path : (code base noQuantum input count).Path) :
    (code base noQuantum input count).depth (fun _ => 1) path ≤ depthBound N count :=
  Nat.add_le_add (NativeRetryChain.code_depth_le base noQuantum input count path.1)
    (tail_depth_le _ path.2)

/-- The final complete context contains exactly all chain cells and the retained selected word. -/
lemma code_context_resident (N count : Nat) :
    (context (NativeRetryChain.context base noQuantum N count) N).residentSpace =
      base.residentSpace + retainedSpace N count := by
  rw [context_resident, NativeRetryChain.context_resident]
  unfold retainedSpace
  ac_rfl

/-- The complete final auxiliary capacity has exactly the same retained additions. -/
lemma code_context_auxiliary (N count : Nat) :
    (context (NativeRetryChain.context base noQuantum N count) N).auxiliarySpace =
      base.auxiliarySpace + retainedSpace N count := by
  rw [context_auxiliary, NativeRetryChain.context_auxiliary]
  unfold retainedSpace
  ac_rfl

/-- The peak combines the actual chain peak and one final selection peak by a maximum. -/
lemma code_resident_le (input : Input N) (count : Nat)
    (path : (code base noQuantum input count).Path) :
    (code base noQuantum input count).peakResidentSpace path ≤
      base.residentSpace + additionalSpace N count := by
  refine (Circuit.peakResidentSpace_seq (NativeRetryChain.code base noQuantum input count)
    (tail (NativeRetryChain.resultRefs base noQuantum N count)) path).le.trans ?_
  apply SpacePool.max_le
  · exact (NativeRetryChain.code_resident_le base noQuantum input count path.1).trans
      (add_le_add (le_refl _) (SpacePool.le_max_left _ _))
  · have bounded := tail_resident_le (NativeRetryChain.resultRefs base noQuantum N count) path.2
    rw [NativeRetryChain.context_resident, add_assoc] at bounded
    exact bounded.trans (add_le_add (le_refl _) (SpacePool.le_max_right _ _))

/-- Retained cells accumulate, while quantum and classical temporary capacity are peak bounds. -/
lemma code_auxiliary_le (input : Input N) (count : Nat)
    (path : (code base noQuantum input count).Path) :
    (code base noQuantum input count).peakAuxiliarySpace path ≤
      base.auxiliarySpace + additionalSpace N count := by
  refine (Circuit.peakAuxiliarySpace_seq (NativeRetryChain.code base noQuantum input count)
    (tail (NativeRetryChain.resultRefs base noQuantum N count)) path).le.trans ?_
  apply SpacePool.max_le
  · exact (NativeRetryChain.code_auxiliary_le base noQuantum input count path.1).trans
      (add_le_add (le_refl _) (SpacePool.le_max_left _ _))
  · have bounded := tail_auxiliary_le (NativeRetryChain.resultRefs base noQuantum N count) path.2
    rw [NativeRetryChain.context_auxiliary, add_assoc] at bounded
    exact bounded.trans (add_le_add (le_refl _) (SpacePool.le_max_right _ _))

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeRetrySelection
