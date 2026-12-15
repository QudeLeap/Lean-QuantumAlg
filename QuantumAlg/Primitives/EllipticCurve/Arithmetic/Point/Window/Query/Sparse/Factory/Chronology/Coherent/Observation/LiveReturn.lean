/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Recorded.Base

/-! # A live complete returned record has an actual live ancestor -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution

noncomputable section

private lemma empty_record_contribution {R : Register} (density : DensityOperator R)
    (operator : HilbertOperator R) (condition : Prop) (decision : Decidable condition)
    (dead : condition → ¬ 0 < density.mass) :
    @ite (HilbertOperator R) condition decision
      (operator * density.matrix * operator.conjTranspose) 0 = 0 := by
  by_cases agrees : condition
  · have empty := density.eq_zero_of_mass_eq_zero
      (le_antisymm (le_of_not_gt (dead agrees)) density.mass_nonneg)
    rw [ite_eq_left agrees, empty]
    simp only [DensityOperator.zero_matrix, mul_zero, zero_mul]
  · exact ite_eq_right agrees

private def HasRecordedAncestor {Original Outcome Returned : Type} {R : Register}
    (input : Original → DensityOperator R)
    (record : Original → Outcome → Returned) (recipient : Returned) : Prop :=
  ∃ source : Original, ∃ outcome : Outcome,
    0 < (input source).mass ∧ record source outcome = recipient

private def emittedRecordMatrix {Original Outcome Returned : Type}
    [Fintype Original] [Fintype Outcome] {R : Register}
    (input : Original → DensityOperator R)
    (record : Original → Outcome → Returned) (operator : Original → Outcome → HilbertOperator R)
    (decideMatch : DecidableEq Returned) (recipient : Returned) : HilbertOperator R :=
  ∑ source, ∑ outcome, @ite (HilbertOperator R) (record source outcome = recipient)
    (decideMatch _ _) (operator source outcome * (input source).matrix *
      (operator source outcome).conjTranspose) 0

private lemma recorded_matrix_empty_of_no_ancestor {Original Outcome Returned : Type}
    [Fintype Original] [Fintype Outcome] {R : Register}
    (input : Original → DensityOperator R)
    (record : Original → Outcome → Returned) (operator : Original → Outcome → HilbertOperator R)
    (decideMatch : DecidableEq Returned) (recipient : Returned)
    (absent : ¬ HasRecordedAncestor input record recipient) :
    emittedRecordMatrix input record operator decideMatch recipient = 0 :=
  Finset.sum_eq_zero fun source _ => Finset.sum_eq_zero fun outcome _ =>
    empty_record_contribution (input source) (operator source outcome)
      (record source outcome = recipient) (decideMatch _ _)
      (fun agrees active => absent ⟨source, outcome, active, agrees⟩)

private lemma positive_mass_matrix_ne_zero {R : Register} (output : DensityOperator R)
    (live : 0 < output.mass) : output.matrix ≠ 0 := by
  intro emptyMatrix
  have empty : output = DensityOperator.zero R :=
    DensityOperator.ext (emptyMatrix.trans DensityOperator.zero_matrix.symm)
  have mass := congrArg DensityOperator.mass empty
  rw [DensityOperator.zero_mass] at mass
  exact (ne_of_gt live) mass

private lemma positive_record_has_live_input {Original Outcome Returned : Type}
    [Fintype Original] [Fintype Outcome] {R : Register}
    (input : Original → DensityOperator R) (output : DensityOperator R)
    (record : Original → Outcome → Returned) (operator : Original → Outcome → HilbertOperator R)
    (decideMatch : DecidableEq Returned) (recipient : Returned)
    (matrix : output.matrix = emittedRecordMatrix input record operator decideMatch recipient)
    (live : 0 < output.mass) :
    HasRecordedAncestor input record recipient := by
  by_contra absent
  exact (positive_mass_matrix_ne_zero output live) (matrix.trans
    (recorded_matrix_empty_of_no_ancestor input record operator decideMatch recipient absent))

private lemma complete_record_has_live_ancestor
    {Original Outcome Returned : Type} [Fintype Original] [Fintype Outcome] [Fintype Returned]
    {R : Register} {state : ExecutionState Original R} {returned : ExecutionState Returned R}
    (step : AlignedMeasuredColumn (Outcome := Outcome) state returned)
    (recipient : Returned) (live : 0 < (returned.block recipient).mass) :
    ∃ source : Original, ∃ outcome : Outcome,
      0 < (state.block source).mass ∧ step.kernel.record source outcome = recipient := by
  have same := congrArg (fun records => (records.block recipient).matrix) step.exactOutput
  exact positive_record_has_live_input state.block (returned.block recipient) step.kernel.record
    step.kernel.operator step.kernel.decide recipient (same.symm.trans (step.kernel.actual _)) live

private lemma live_record_invariant_through_window
    {Original Outcome Returned : Type} [Fintype Original] [Fintype Outcome] [Fintype Returned]
    {R : Register} {state : ExecutionState Original R} {returned : ExecutionState Returned R}
    (step : AlignedMeasuredColumn (Outcome := Outcome) state returned)
    (before : Original → Prop) (after : Returned → Prop)
    (supported : ∀ entry, 0 < (state.block entry).mass → before entry)
    (preserves : ∀ entry outcome, before entry → after (step.kernel.record entry outcome))
    (recipient : Returned) (live : 0 < (returned.block recipient).mass) : after recipient := by
  obtain ⟨entry, outcome, active, same⟩ := complete_record_has_live_ancestor step recipient live
  exact same ▸ preserves entry outcome (supported entry active)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
