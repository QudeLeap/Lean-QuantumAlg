/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Branch

/-! # A protected read commutes with a certified recorded Kraus map -/

namespace QuantumAlg.Execution.Instrument

noncomputable section

variable {Original Outcome Returned Value : Type}
  [Fintype Original] [Fintype Outcome] [Fintype Returned]
  [DecidableEq Returned] [DecidableEq Value] {Reference : Register}

/-- The complete record equation, with the actual finite outcomes of every original label. -/
private def RecordedBlocks (execute : ExecutionState Original Reference →
    ExecutionState Returned Reference) (record : Original → Outcome → Returned)
    (operator : Original → Outcome → HilbertOperator Reference) : Prop :=
  ∀ state returned, ((execute state).block returned).matrix =
    ∑ original, ∑ outcome,
      if record original outcome = returned then
        operator original outcome * (state.block original).matrix *
          (operator original outcome).conjTranspose
      else 0

/-- The same observed value can select the original or returned records of the certified map. -/
lemma selectClassical_of_recordedBlocks (execute : ExecutionState Original Reference →
    ExecutionState Returned Reference) (record : Original → Outcome → Returned)
    (operator : Original → Outcome → HilbertOperator Reference)
    (blocks : RecordedBlocks execute record operator)
    (readBefore : Original → Value) (readAfter : Returned → Value) (value : Value)
    (kept : ∀ original outcome, readAfter (record original outcome) = readBefore original)
    (state : ExecutionState Original Reference) :
    execute (state.selectClassical readBefore value) =
      (execute state).selectClassical readAfter value := by
  apply ExecutionState.ext
  intro returned
  apply DensityOperator.ext
  rw [ExecutionState.selectClassical_block]
  by_cases present : readAfter returned = value
  · rw [ite_eq_left present, blocks, blocks]
    apply Finset.sum_congr rfl
    intro original _
    apply Finset.sum_congr rfl
    intro outcome _
    by_cases same : record original outcome = returned
    · have observation := kept original outcome
      rw [same] at observation
      have old : readBefore original = value := observation.symm.trans present
      rw [ite_eq_left same, ite_eq_left same, ExecutionState.selectClassical_block, ite_eq_left old]
    · rw [ite_eq_right same, ite_eq_right same]
  · rw [ite_eq_right present, DensityOperator.zero_matrix, blocks]
    apply Finset.sum_eq_zero
    intro original _
    apply Finset.sum_eq_zero
    intro outcome _
    by_cases same : record original outcome = returned
    · have actual : readAfter returned = readBefore original := same ▸ kept original outcome
      have old : readBefore original ≠ value := fun eq => present (actual.trans eq)
      rw [ite_eq_left same, ExecutionState.selectClassical_block, ite_eq_right old,
        DensityOperator.zero_matrix, mul_zero, zero_mul]
    · rw [ite_eq_right same]

/-- When the certified raw map preserves total mass, it preserves the selected mass as well. -/
lemma selectedMass_of_recordedBlocks (execute : ExecutionState Original Reference →
    ExecutionState Returned Reference) (record : Original → Outcome → Returned)
    (operator : Original → Outcome → HilbertOperator Reference)
    (blocks : RecordedBlocks execute record operator)
    (preservesMass : ∀ state, (execute state).mass = state.mass)
    (readBefore : Original → Value) (readAfter : Returned → Value) (value : Value)
    (kept : ∀ original outcome, readAfter (record original outcome) = readBefore original)
    (state : ExecutionState Original Reference) :
    ((execute state).selectClassical readAfter value).mass =
      (state.selectClassical readBefore value).mass :=
  (congrArg ExecutionState.mass
    (selectClassical_of_recordedBlocks execute record operator blocks readBefore readAfter
      value kept state)).symm.trans (preservesMass _)

end

end QuantumAlg.Execution.Instrument
