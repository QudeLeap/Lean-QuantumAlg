/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Recorded.Join
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.PhaseColumn

/-! # A chronological column consumes the exact earlier record under the same joint mask -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution

noncomputable section

private lemma aligned_record_column_step
    {kind : ProblemKind} {ctx : RuntimeCtx kind} {Reference : Register}
    {Original Hidden History First Last FirstMask LastMask : Type}
    [Fintype Original] [Fintype Hidden] [Fintype History] [Fintype First] [Fintype Last]
    [Fintype FirstMask] [Fintype LastMask]
    {input : ExecutionState Original (ctx.register.prod Reference)}
    {middle : State ctx Reference (Hidden × (History × First))}
    {returned : State ctx Reference (Hidden × ((History × First) × Last))}
    (first : AlignedMeasuredColumn (Outcome := FirstMask) input middle)
    (last : AlignedMeasuredColumn (Outcome := LastMask) middle returned)
    (entry : Original) (mask : FirstMask × LastMask)
    (source part terminal : (ctx.register.prod Reference).Index) (firstWeight lastWeight : ℂ)
    (head : PointColumnAction (first.kernel.operator entry mask.1) source part firstWeight)
    (tail : PointColumnAction (last.kernel.operator (first.kernel.record entry mask.1) mask.2)
      part terminal lastWeight) :
    PointColumnAction ((aligned_chronology_record_step first last).kernel.operator entry mask)
      source terminal (firstWeight * lastWeight) := by
  rw [aligned_record_operator_product]
  exact point_column_compose _ _ source part terminal firstWeight lastWeight head tail

private lemma chronological_column_phase_product
    (firstColumn lastColumn firstArithmetic lastArithmetic before middle after : ℂ)
    (first : before * firstColumn = firstArithmetic * middle)
    (last : middle * lastColumn = lastArithmetic * after) :
    before * (firstColumn * lastColumn) = (firstArithmetic * lastArithmetic) * after := by
  rw [← mul_assoc before firstColumn lastColumn, first,
    mul_assoc firstArithmetic middle lastColumn, last,
    ← mul_assoc firstArithmetic lastArithmetic after]

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
