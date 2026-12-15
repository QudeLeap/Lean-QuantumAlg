/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.CertifiedReturn
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Suffix.PhaseCoordinates

/-! # One measured kernel transports both its retained legality and its local phase -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling
open QuantumFourierTransform.Semiclassical.Window
  QuantumFourierTransform.Semiclassical.Window.Source
open QuantumAlg.EllipticCurve.FullRange

noncomputable section

private def recorded_phase_for_scheduled_suffix
    {ctx : RuntimeCtx .quantum} {width : Nat} {R : Register}
    (references : BitPosition width → CWriteRef ctx (.finite 2))
    (source : Branch width) (entry rawStore returned : Store ctx)
    (index : WindowIndex width) (rest : List (WindowIndex width))
    (scheduled : ScheduledSuffix (index :: rest))
    (basis : Nat → R.Index) (raw actual : HilbertOperator R) (arithmetic : ℂ)
    (sameOperator : actual = raw) (sameStore : returned = rawStore)
    (legal : Store ctx → Prop) (retained : legal rawStore) :=
  let before := basis (consumedWindows (index :: rest))
  let after := basis (consumedWindows rest)
  let oldPhase := chronologicalPhaseAtCut references (consumedWindows (index :: rest)) entry source
  let nextPhase := fun store => chronologicalPhaseAtCut references (consumedWindows rest)
    store source
  let chrono := chronological_point_column_at_suffix references source entry rawStore index
    rest scheduled basis raw arithmetic
  let bound := measured_phase_at_certified_return sameOperator sameStore nextPhase
    before after arithmetic oldPhase
  fun phase => PLift.up (And.intro ((congrArg legal sameStore).mpr retained)
    (bound (chrono phase).down))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
