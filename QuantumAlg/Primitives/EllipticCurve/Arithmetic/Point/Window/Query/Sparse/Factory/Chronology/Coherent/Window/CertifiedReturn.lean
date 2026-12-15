/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.PhaseFold
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.ResultTrace

/-! # A retag of the literal returned history keeps the same phase and protected reads -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma measured_phase_at_certified_return {R : Register} {C : Type}
    {raw certified : HilbertOperator R} {actual shown : C}
    (sameOperator : certified = raw) (sameStore : shown = actual)
    (observe : C → ℂ) (origin target : R.Index) (arithmetic incoming : ℂ)
    (proved : ColumnPhaseLaw raw origin target arithmetic incoming (observe actual)) :
    ColumnPhaseLaw certified origin target arithmetic incoming (observe shown) := by
  subst certified
  subst shown
  exact proved

private lemma measured_trace_at_certified_return {Index : Type}
    {ctx : RuntimeCtx .quantum} {width : Nat} {size : Index → Nat}
    (position : ∀ index, Fin (size index) → BitPosition width)
    (results : BitPosition width → CWriteRef ctx (.finite 2))
    (before : Store ctx) {actual shown : Store ctx} (same : shown = actual)
    (indices : List Index) (values : WindowOutcomeBits (indices.map size))
    (trace : WindowWriteTrace position results before actual indices values) :
    WindowWriteTrace position results before shown indices values :=
  same.symm ▸ trace

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
