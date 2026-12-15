/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.PhaseFold
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Born

/-! # The original phase coefficient gives the exact entries of the full measured operator -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open QuantumAlg.EllipticCurve.FullRange.FreeWidth

noncomputable section

attribute [local instance] Classical.decEq

private lemma recorded_column_of_ket {R : Register} (operator : HilbertOperator R)
    (source target : R.Index) (weight : ℂ)
    (measured : PointColumnAction operator source target weight) :
    RecordedColumn operator source target weight := by
  intro row
  have coordinate := congrArg (fun vector : HilbertVector R => vector row) measured
  simpa only [HilbertOperator.applyVec_ket, PiLp.smul_apply, smul_eq_mul,
    NormalizedVector.ket_apply, mul_ite, mul_one, mul_zero, ite_decisions_irrel] using coordinate

private lemma recorded_column_with_complete_phase {R : Register} (operator : HilbertOperator R)
    (source target : R.Index) (arithmetic initial terminal coefficient : ℂ)
    (readout : ColumnPhaseLaw operator source target arithmetic initial terminal)
    (initialPhase : initial = 1) (completePhase : terminal = coefficient) :
    RecordedColumn operator source target (arithmetic * coefficient) := by
  obtain ⟨weight, measured, actual⟩ := readout
  rw [initialPhase, one_mul, completePhase] at actual
  exact actual ▸ recorded_column_of_ket operator source target weight measured

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
