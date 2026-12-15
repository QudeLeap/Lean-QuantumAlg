/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Actual.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.PhaseColumn

/-! # Exact ket columns of the same paid scope and retained two-operator window kernel -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace.AllocationSource

noncomputable section

private lemma certified_bank_column_action
    {Original Prepared Measured Returned Outcome : Type}
    [Fintype Original] [Fintype Prepared] [Fintype Measured] [Fintype Returned] [Fintype Outcome]
    {Outer Inner : Register} {source : ExecutionState Original Outer}
    (head : ScopedUnitaryHead (Prepared := Prepared) (S := Inner) source)
    (arithmetic : MeasuredColumnBlocks Prepared Measured Outcome head.output)
    {returned : ExecutionState Returned Outer} {release : Measured → Returned}
    {decision : DecidableEq Returned}
    (exit : returned = @ExecutionState.mapClassical Measured Returned _ _ Outer decision
      (castScopeRegister head.scope.symm arithmetic.output) release)
    (incoming : Original) (outcome : Outcome)
    (original successor : Outer.Index) (fed : Inner.Index) (coefficient : ℂ)
    (first : PointColumnAction head.operator
      (cast (congrArg Register.Index head.scope) original) fed 1)
    (second : PointColumnAction (arithmetic.operator (head.record incoming) outcome)
      fed (cast (congrArg Register.Index head.scope) successor) coefficient) :
    PointColumnAction ((certified_bank_from_records head arithmetic exit).operator
      incoming outcome) original successor coefficient := by
  have action := point_column_compose (head.operator : HilbertOperator Inner)
    (arithmetic.operator (head.record incoming) outcome)
    (cast (congrArg Register.Index head.scope) original) fed
    (cast (congrArg Register.Index head.scope) successor) 1 coefficient first second
  have exactAction : PointColumnAction
      (arithmetic.operator (head.record incoming) outcome * (head.operator : HilbertOperator Inner))
      (cast (congrArg Register.Index head.scope) original)
      (cast (congrArg Register.Index head.scope) successor) coefficient := by
    simpa only [one_mul] using action
  exact move_operator_column_scope head.scope _ original successor coefficient exactAction

private lemma certified_bank_exit_column_action
    {Original Prepared Measured Returned Outcome : Type}
    [Fintype Original] [Fintype Prepared] [Fintype Measured] [Fintype Returned] [Fintype Outcome]
    {Outer Inner : Register} {source : ExecutionState Original Outer}
    (head : ScopedUnitaryHead (Prepared := Prepared) (S := Inner) source)
    (arithmetic : MeasuredColumnBlocks Prepared Measured Outcome head.output)
    (exit : RecordedScopeExit (D := Returned) (S := Outer) arithmetic.output)
    (incoming : Original) (outcome : Outcome)
    (original successor : Outer.Index) (fed : Inner.Index) (coefficient : ℂ)
    (first : PointColumnAction head.operator
      (cast (congrArg Register.Index head.scope) original) fed 1)
    (second : PointColumnAction (arithmetic.operator (head.record incoming) outcome)
      fed (cast (congrArg Register.Index head.scope) successor) coefficient) :
    PointColumnAction ((certified_bank_with_exit head arithmetic exit).operator
      incoming outcome) original successor coefficient :=
  certified_bank_column_action (returned := exit.output) (decision := exit.decide)
    head arithmetic exit.actual incoming outcome original successor fed coefficient first second

private lemma certified_readout_column_action
    {Original Earlier BeforeRetag Returned PointBits InverseBits : Type}
    [Fintype Original] [Fintype Earlier] [Fintype BeforeRetag] [Fintype Returned]
    [Fintype PointBits] [Fintype InverseBits] {R : Register}
    {input : ExecutionState Original R} {output : ExecutionState Returned R}
    (point : MeasuredColumnBlocks Original Earlier PointBits input)
    (inverse : MeasuredColumnBlocks Earlier BeforeRetag InverseBits point.output)
    {retag : BeforeRetag → Returned} {decision : DecidableEq Returned}
    (join : output = @ExecutionState.mapClassical BeforeRetag Returned _ _ R decision
      inverse.output retag)
    (incoming : Original) (outcomes : PointBits × InverseBits)
    (source middle terminal : R.Index) (arithmetic readout : ℂ)
    (first : PointColumnAction (point.operator incoming outcomes.1)
      source middle arithmetic)
    (second : PointColumnAction
      (inverse.operator (point.record incoming outcomes.1) outcomes.2) middle terminal readout) :
    PointColumnAction ((certified_bank_readout point inverse join).operator incoming outcomes)
      source terminal (arithmetic * readout) :=
  point_column_compose (point.operator incoming outcomes.1)
    (inverse.operator (point.record incoming outcomes.1) outcomes.2)
    source middle terminal arithmetic readout first second

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
