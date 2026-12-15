/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Step
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.PhaseFold

/-! # The actual measured columns propagate support across the two original affine labels -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution

noncomputable section

attribute [local instance] Classical.propDecidable

private def witnessed_column_weight {R : Register} (operator : HilbertOperator R)
    (start terminal : R.Index) (allowed : Prop)
    (live : allowed → ∃ weight : ℂ, PointColumnAction operator start terminal weight) : ℂ :=
  if admissible : allowed then Classical.choose (live admissible) else 0

private lemma witnessed_column_action {R : Register} (operator : HilbertOperator R)
    (start terminal : R.Index) (allowed : Prop)
    (live : allowed → ∃ weight : ℂ, PointColumnAction operator start terminal weight)
    (present : allowed) :
    PointColumnAction operator start terminal
      (witnessed_column_weight operator start terminal allowed live) := by
  unfold witnessed_column_weight
  rw [dite_eq_left present]
  exact Classical.choose_spec (live present)

private lemma observed_pair_support_step
    {Original Outcome Returned : Type} [Fintype Original] [Fintype Outcome] [Fintype Returned]
    {R : Register} {state : ExecutionState Original R} {returned : ExecutionState Returned R}
    (step : AlignedMeasuredColumn (Outcome := Outcome) state returned)
    (left right nextLeft nextRight : R.Index)
    (sources : ∀ entry : Original, PairRowSupport (state.block entry).matrix left right)
    (first : ∀ entry outcome, 0 < (state.block entry).mass →
      ∃ weight, PointColumnAction (step.kernel.operator entry outcome) left nextLeft weight)
    (second : ∀ entry outcome, 0 < (state.block entry).mass →
      ∃ weight, PointColumnAction (step.kernel.operator entry outcome) right nextRight weight) :
    ∀ entry : Returned, PairRowSupport (returned.block entry).matrix nextLeft nextRight :=
  aligned_record_pair_support step left right nextLeft nextRight
    (fun entry outcome => witnessed_column_weight _ left nextLeft _ (first entry outcome))
    (fun entry outcome => witnessed_column_weight _ right nextRight _ (second entry outcome))
    sources
    (fun entry outcome live => witnessed_column_action _ left nextLeft _ (first entry outcome) live)
    (fun entry outcome live =>
      witnessed_column_action _ right nextRight _ (second entry outcome) live)

private lemma column_phase_has_action {R : Register} (operator : HilbertOperator R)
    (start terminal : R.Index) (arithmetic earlier later : ℂ)
    (known : ColumnPhaseLaw operator start terminal arithmetic earlier later) :
    ∃ weight, PointColumnAction operator start terminal weight := by
  obtain ⟨weight, column, _⟩ := known
  exact ⟨weight, column⟩

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
