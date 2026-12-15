/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Composition
import all QuantumAlg.Util.Logic.Ite

/-! # One true deterministic prep record composes into every measured Point branch -/

namespace QuantumAlg.Execution

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.decEq

private lemma deterministic_head_blocks {Original Prepared : Type}
    [Fintype Original] [Fintype Prepared] {R : Register}
    (input : ExecutionState Original R) (prepared : ExecutionState Prepared R)
    (headRecord : Original → Prepared) (head : UnitaryOperator R)
    {decision : DecidableEq Prepared}
    (actual : prepared = @ExecutionState.mapClassical Original Prepared _ _ R decision
      (input.applyUnitary (fun _ => head)) headRecord) (result : Prepared) :
    (prepared.block result).matrix =
      ∑ original, ∑ _path : Unit, if headRecord original = result then
        (head : HilbertOperator R) * (input.block original).matrix *
          (head : HilbertOperator R).conjTranspose else 0 := by
  rw [actual, ExecutionState.mapClassical_block_matrix]
  simp only [Fintype.sum_unique, ExecutionState.applyUnitary_block,
    DensityOperator.applyUnitary_matrix]

private lemma deterministic_head_then_recorded {Original Prepared Outcome Returned : Type}
    [Fintype Original] [Fintype Prepared] [Fintype Outcome] [Fintype Returned] {R : Register}
    (input : ExecutionState Original R) (prepared : ExecutionState Prepared R)
    (output : ExecutionState Returned R) (headRecord : Original → Prepared)
    (tailRecord : Prepared → Outcome → Returned)
    (head : UnitaryOperator R) (tail : Prepared → Outcome → HilbertOperator R)
    {decision : DecidableEq Prepared}
    (headActual : prepared = @ExecutionState.mapClassical Original Prepared _ _ R decision
      (input.applyUnitary (fun _ => head)) headRecord)
    (tailActual : ∀ result, (output.block result).matrix = ∑ after, ∑ outcome,
      if tailRecord after outcome = result then
        tail after outcome * (prepared.block after).matrix * (tail after outcome).conjTranspose
      else 0) (result : Returned) :
    (output.block result).matrix =
      ∑ original, ∑ outcome, if tailRecord (headRecord original) outcome = result then
        (tail (headRecord original) outcome * (head : HilbertOperator R)) *
          (input.block original).matrix *
          (tail (headRecord original) outcome * (head : HilbertOperator R)).conjTranspose
      else 0 := by
  have first result : (prepared.block result).matrix = ∑ original, ∑ _path : Unit,
      @ite (HilbertOperator R) (headRecord original = result)
        (Classical.decEq Prepared _ _)
        ((head : HilbertOperator R) * (input.block original).matrix *
          (head : HilbertOperator R).conjTranspose) 0 := by
    refine (deterministic_head_blocks input prepared headRecord head (decision := decision)
      headActual result).trans ?_
    refine Finset.sum_congr rfl fun original _ => Finset.sum_congr rfl fun _ _ => ?_
    exact ite_decisions_irrel _ _ _ _
  have same := fed_composed_blocks input prepared output
    (fun original (_ : Unit) => headRecord original) tailRecord
    (fun _ _ => (head : HilbertOperator R)) tail
    first tailActual result
  simpa only [Fintype.sum_unique] using same

end

end QuantumAlg.Execution
