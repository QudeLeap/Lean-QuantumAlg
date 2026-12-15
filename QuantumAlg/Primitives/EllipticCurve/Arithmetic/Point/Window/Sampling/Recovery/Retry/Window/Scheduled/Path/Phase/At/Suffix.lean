/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Suffix.PhaseCoordinates
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Index
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Phase.Transport

/-! # Read the scheduled phase and retained legality at the same suffix -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source
open QuantumAlg.EllipticCurve.FullRange

noncomputable section

private def recorded_scheduled_phase_for_suffix
    {ctx : RuntimeCtx .quantum} {width : Nat} {R : Register}
    (references : BitPosition width → CWriteRef ctx (.finite 2))
    (source : Branch width) (entry returned : Store ctx)
    (index : WindowIndex width) (rest : List (WindowIndex width))
    (scheduled : ScheduledSuffix (index :: rest))
    (basis : Nat → R.Index) (operator : HilbertOperator R) (arithmetic : ℂ)
    (legal : Store ctx → Prop) (retained : legal returned) :=
  let position := positionForWindowIndex index
  let move := chronological_point_column_at_suffix references source entry returned index
    rest scheduled basis operator arithmetic
  fun (phase : ScheduledPathCutPhase references position.val entry returned source operator
      (basis position.val) (basis (position.val + 1)) arithmetic) =>
    let moved := move phase
    @PLift.up _ (And.intro retained moved.down)

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
