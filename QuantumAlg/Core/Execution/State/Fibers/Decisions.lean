/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module
public import QuantumAlg.Core.Execution.State.Fibers

/-! # Choice independence and pointwise congruence of complete actual-state fibers -/

namespace QuantumAlg.ExecutionState
open scoped BigOperators
noncomputable section

/-- The same complete four fibers agree for any decisions on the same record equality. -/
public lemma recordedFourSandwichBlocks_apply_decision
    {Original Paths Reset Clear Label : Type}
    [Fintype Original] [Fintype Paths] [Fintype Reset] [Fintype Clear] {R : Register}
    (state : ExecutionState Original R)
    (record : Original → Paths → Reset → Clear → Label)
    (operator : Original → Paths → Reset → Clear → HilbertOperator R) (returned : Label)
    (decision : ∀ original paths resetPath clearPath,
      Decidable (record original paths resetPath clearPath = returned)) :
    recordedFourSandwichBlocks state record operator returned =
      ∑ original, ∑ paths, ∑ resetPath, ∑ clearPath,
        @ite (HilbertOperator R) (record original paths resetPath clearPath = returned)
          (decision original paths resetPath clearPath)
          (operator original paths resetPath clearPath * (state.block original).matrix *
            Matrix.conjTranspose (operator original paths resetPath clearPath)) 0 := by
  have same : decision = (fun original paths resetPath clearPath =>
      Classical.propDecidable (record original paths resetPath clearPath = returned)) :=
    Subsingleton.elim _ _
  cases same
  rfl

/-- Equality of actual-state sandwiches transports through every retained record and fiber. -/
public lemma recordedFourSandwichBlocks_congr_sandwich
    {Original Paths Reset Clear Label : Type}
    [Fintype Original] [Fintype Paths] [Fintype Reset] [Fintype Clear] {R : Register}
    (state : ExecutionState Original R) (record : Original → Paths → Reset → Clear → Label)
    (left right : Original → Paths → Reset → Clear → HilbertOperator R)
    (same : ∀ original paths resetPath clearPath,
      left original paths resetPath clearPath * (state.block original).matrix *
          Matrix.conjTranspose (left original paths resetPath clearPath) =
        right original paths resetPath clearPath * (state.block original).matrix *
          Matrix.conjTranspose (right original paths resetPath clearPath)) :
    recordedFourSandwichBlocks state record left =
      recordedFourSandwichBlocks state record right := by
  funext returned
  unfold recordedFourSandwichBlocks
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro paths _
  apply Finset.sum_congr rfl
  intro resetPath _
  apply Finset.sum_congr rfl
  intro clearPath _
  exact congrArg (fun value => @ite (HilbertOperator R)
    (record original paths resetPath clearPath = returned)
    (Classical.propDecidable _) value 0) (same original paths resetPath clearPath)

end
end QuantumAlg.ExecutionState
