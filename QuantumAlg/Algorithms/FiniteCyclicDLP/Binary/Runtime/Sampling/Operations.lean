/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Accounting.Operations
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling
import all QuantumAlg.Core.Base.Depth.WeightedCost
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Core.Execution.Classical.Composition.Range

/-! # Actual slot loading and paid count comparison contribute separate native operations -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalRoutines

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {countWidth : Nat}

private def slotComparisonEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (countWidth : Nat) : ResourcePool model :=
  ConstantWord.envelope model countWidth + ResourcePool.singleton
    (.classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordBinary .lessThan countWidth)))

private lemma selectSlot_pool_le (reads : RetryReads ctx countWidth) (slot : Nat)
    (path : (selectSlot (model := model) reads slot).Path) :
    (selectSlot (model := model) reads slot).resourcePool path ≤
      slotComparisonEnvelope model countWidth := by
  let load := ConstantWord.circuit (model := model) reads.slot slot
  let compare := BitWord.instruction (execution := model) (compareOp reads)
  change load.resourcePool path.1 + compare.resourcePool path.2 ≤ _
  refine add_le_add (ConstantWord.constantWord_pool_le reads.slot slot path.1) ?_
  unfold compare Circuit.resourcePool
  rw [BitWord.bitWord_instruction_eventTrace]
  rfl

private lemma selectedSlot_pool_le (reads : RetryReads ctx countWidth) (slot : Nat)
    (round : Circuit model ctx ctx) (budget : ResourcePool model)
    (bounded : ∀ path : round.Path, round.resourcePool path ≤ budget)
    (path : (selectedSlot reads slot round).Path) :
    (selectedSlot reads slot round).resourcePool path ≤
      slotComparisonEnvelope model countWidth + budget := by
  let test := selectSlot (model := model) reads slot
  let branch := Circuit.ifBit (activeInput reads) round (.id ctx)
  change test.resourcePool path.1 + branch.resourcePool path.2 ≤ _
  refine add_le_add (selectSlot_pool_le reads slot path.1) ?_
  cases path.2 with
  | inl ran => exact bounded ran
  | inr _ => exact zero_le

/-- Every stored slot pays its actual comparison and at most one round allowance. -/
lemma selectedSampling_pool_le (reads : RetryReads ctx countWidth) (capacity : Nat)
    (labels : Fin capacity → Nat) (round : Fin capacity → Circuit model ctx ctx)
    (budget : ResourcePool model)
    (bounded : ∀ index path, (round index).resourcePool path ≤ budget)
    (path : (selectedSampling reads capacity labels round).Path) :
    (selectedSampling reads capacity labels round).resourcePool path ≤
      capacity • (slotComparisonEnvelope model countWidth + budget) :=
  Circuit.forRange_pool_le capacity (fun index => selectedSlot reads (labels index)
    (round index)) _ (fun index => selectedSlot_pool_le reads (labels index) (round index)
      budget (bounded index)) path

omit [BitWord.Selected model] in
private lemma forRange_operationWork_le (capacity : Nat)
    (round : Fin capacity → Circuit model ctx ctx) (perSlot : Nat)
    (bounded : ∀ index path, operationWork (round index) path ≤ perSlot)
    (path : (Circuit.forRange capacity round).Path) :
    operationWork (Circuit.forRange capacity round) path ≤ capacity * perSlot := by
  induction capacity with
  | zero =>
    change 0 ≤ 0 * perSlot
    exact Nat.zero_le _
  | succ capacity ih =>
    let tail := Circuit.forRange capacity (fun index => round index.succ)
    change operationWork ((round 0).seq tail) path ≤ (capacity + 1) * perSlot
    rw [operationWork_seq (round 0) tail path, Nat.succ_mul]
    exact (Nat.add_le_add (bounded 0 path.1)
      (ih _ (fun index => bounded index.succ) path.2)).trans_eq (Nat.add_comm _ _)

private def slotComparisonWork (model : ExecutionModel) [BitWord.Selected model]
    (countWidth : Nat) : Nat :=
  ResourcePool.weightedCount operationWeight (slotComparisonEnvelope model countWidth)

/-- Numerical accounting for every actually executed native comparison and selected round. -/
lemma selectedSampling_operationWork_le (reads : RetryReads ctx countWidth) (capacity : Nat)
    (labels : Fin capacity → Nat) (round : Fin capacity → Circuit model ctx ctx)
    (perRound : Nat) (bounded : ∀ index path, operationWork (round index) path ≤ perRound)
    (path : (selectedSampling reads capacity labels round).Path) :
    operationWork (selectedSampling reads capacity labels round) path ≤
      capacity * (slotComparisonWork model countWidth + perRound) := by
  apply forRange_operationWork_le capacity _ _ ?_ path
  intro index slot
  let comparison := selectSlot (model := model) reads (labels index)
  let choose := Circuit.ifBit (activeInput reads) (round index) (.id ctx)
  change operationWork (comparison.seq choose) slot ≤ _
  rw [operationWork_seq comparison choose slot]
  apply Nat.add_le_add
  · exact ResourcePool.weightedCount_mono operationWeight
      (selectSlot_pool_le reads (labels index) slot.1)
  · cases slot.2 with
    | inl taken => exact bounded index taken
    | inr _ => exact Nat.zero_le _

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
