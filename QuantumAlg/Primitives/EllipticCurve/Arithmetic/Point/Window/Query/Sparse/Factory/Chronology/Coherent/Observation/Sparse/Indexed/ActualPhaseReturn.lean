/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Scheduled.Return
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Scheduled.Pair
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Step.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Paired.At

/-! # The actual sparse geometry transports a measured column through its scheduled return -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source ClassicalRoutines.EllipticCurve
open ClassicalAlgorithms.Modular Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def sparse_phase_at_actual_scheduled_return
    (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
    (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (odd : Arithmetic.Sparse.modulus params % 2 = 1)
    (nontrivial : 1 < Arithmetic.Sparse.modulus params)
    (Reference : Register) (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (external : Reference.Index)
    (index : WindowIndex (Nat.add scalarWidth 4)) (rest : ScheduledWindowSuffix scalarWidth) :=
  let ctx := chronologicalPreparedContext base capacity scalarWidth empty
  let outer := chronologicalRetainedContext base capacity scalarWidth empty
  let total := Nat.add scalarWidth 4
  let references := @retainedWindowResults ctx total
  let wire := retained_factory_point_wires base capacity scalarWidth empty
  let label (steps : Nat) := pointBranchLabel (ctx := outer)
    wire witness offset Reference steps branch external
  let next := SparsePaidSuffixStore base capacity scalarWidth empty params within odd nontrivial
    witness offset rest
  let weight : ℂ := @Inputs.originalPointWordAmplitude capacity
  let register := outer.register.prod (PairedExecutionReference scalarWidth Reference)
  let transport := @recorded_phase_for_scheduled_suffix outer total register references branch
  fun entry rawStore returned scheduled raw actual sameOperator sameStore retained =>
    transport entry rawStore returned index rest scheduled label raw actual weight sameOperator
      sameStore (fun _ => next returned) retained

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
