/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Composition
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.Column.Blocks
import all QuantumAlg.Util.Logic.Ite

/-! # The actual inverse readout multiplies each earlier full Point column on its real record -/

namespace QuantumAlg.Execution

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.decEq

private lemma recorded_point_then_inverse
    {Original Earlier BeforeRetag Returned PointBits InverseBits : Type}
    [Fintype Original] [Fintype Earlier] [Fintype BeforeRetag] [Fintype Returned]
    [Fintype PointBits] [Fintype InverseBits] {R : Register}
    (input : ExecutionState Original R) (bank : ExecutionState Earlier R)
    (inverse : ExecutionState BeforeRetag R) (output : ExecutionState Returned R)
    (pointRecord : Original → PointBits → Earlier)
    (inverseRecord : Earlier → InverseBits → BeforeRetag) (retag : BeforeRetag → Returned)
    (pointOp : Original → PointBits → HilbertOperator R)
    (inverseOp : Earlier → InverseBits → HilbertOperator R)
    {pointDecision : DecidableEq Earlier} {inverseDecision : DecidableEq BeforeRetag}
    {retagDecision : DecidableEq Returned}
    (pointActual : ∀ result, (bank.block result).matrix = ∑ original, ∑ point,
      @ite (HilbertOperator R) (pointRecord original point = result) (pointDecision _ _)
        (pointOp original point * (input.block original).matrix *
          (pointOp original point).conjTranspose) 0)
    (inverseActual : ∀ result, (inverse.block result).matrix = ∑ first, ∑ measured,
      @ite (HilbertOperator R) (inverseRecord first measured = result) (inverseDecision _ _)
        (inverseOp first measured * (bank.block first).matrix *
          (inverseOp first measured).conjTranspose) 0)
    (join : output = @ExecutionState.mapClassical BeforeRetag Returned _ _ R retagDecision
      inverse retag) (result : Returned) :
    let record original (both : PointBits × InverseBits) :=
      inverseRecord (pointRecord original both.1) both.2
    let operator original (both : PointBits × InverseBits) :=
      inverseOp (pointRecord original both.1) both.2 * pointOp original both.1
    (output.block result).matrix = ∑ original, ∑ both : PointBits × InverseBits,
      @ite (HilbertOperator R) (retag (record original both) = result) (retagDecision _ _)
        (operator original both * (input.block original).matrix *
          (operator original both).conjTranspose) 0 := by
  intro record operator
  have first target : (bank.block target).matrix = ∑ original, ∑ point,
      @ite (HilbertOperator R) (pointRecord original point = target)
        (Classical.decEq Earlier _ _)
        (pointOp original point * (input.block original).matrix *
          (pointOp original point).conjTranspose) 0 := by
    refine (pointActual target).trans ?_
    refine Finset.sum_congr rfl fun original _ => Finset.sum_congr rfl fun point _ => ?_
    exact ite_decisions_irrel _ _ _ _
  have last target : (inverse.block target).matrix = ∑ prior, ∑ measured,
      @ite (HilbertOperator R) (inverseRecord prior measured = target)
        (Classical.decEq BeforeRetag _ _)
        (inverseOp prior measured * (bank.block prior).matrix *
          (inverseOp prior measured).conjTranspose) 0 := by
    refine (inverseActual target).trans ?_
    refine Finset.sum_congr rfl fun prior _ => Finset.sum_congr rfl fun measured _ => ?_
    exact ite_decisions_irrel _ _ _ _
  have product := fed_composed_blocks input bank inverse pointRecord inverseRecord pointOp
    inverseOp first last
  have fibers target : (inverse.block target).matrix = ∑ original,
      ∑ both : PointBits × InverseBits,
        @ite (HilbertOperator R) (record original both = target)
          (Classical.decEq BeforeRetag _ _)
          (operator original both * (input.block original).matrix *
            (operator original both).conjTranspose) 0 := by
    refine (product target).trans ?_
    apply Finset.sum_congr rfl
    intro original _
    rw [Fintype.sum_prod_type]
  rw [join]
  exact @Instrument.mapClassical_retained_matrix Original (PointBits × InverseBits)
    BeforeRetag Returned _ _ _ _ (Classical.decEq BeforeRetag) retagDecision R inverse record
    (fun original both => operator original both * (input.block original).matrix *
      (operator original both).conjTranspose) fibers retag result

private def complete_inverse_from_records
    {Original Earlier BeforeRetag Returned PointBits InverseBits : Type}
    [Fintype Original] [Fintype Earlier] [Fintype BeforeRetag] [Fintype Returned]
    [Fintype PointBits] [Fintype InverseBits] {R : Register}
    {input : ExecutionState Original R} {bank : ExecutionState Earlier R}
    {inverse : ExecutionState BeforeRetag R} {output : ExecutionState Returned R}
    {pointRecord : Original → PointBits → Earlier}
    {inverseRecord : Earlier → InverseBits → BeforeRetag} {retag : BeforeRetag → Returned}
    {pointOp : Original → PointBits → HilbertOperator R}
    {inverseOp : Earlier → InverseBits → HilbertOperator R}
    {pointDecision : DecidableEq Earlier} {inverseDecision : DecidableEq BeforeRetag}
    {retagDecision : DecidableEq Returned}
    (pointActual : ∀ result, (bank.block result).matrix = ∑ original, ∑ point,
      @ite (HilbertOperator R) (pointRecord original point = result) (pointDecision _ _)
        (pointOp original point * (input.block original).matrix *
          (pointOp original point).conjTranspose) 0)
    (inverseActual : ∀ result, (inverse.block result).matrix = ∑ first, ∑ measured,
      @ite (HilbertOperator R) (inverseRecord first measured = result) (inverseDecision _ _)
        (inverseOp first measured * (bank.block first).matrix *
          (inverseOp first measured).conjTranspose) 0)
    (join : output = @ExecutionState.mapClassical BeforeRetag Returned _ _ R retagDecision
      inverse retag) :=
  PLift.up (recorded_point_then_inverse input bank inverse output pointRecord inverseRecord retag
    pointOp inverseOp pointActual inverseActual join)

end

end QuantumAlg.Execution

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution

noncomputable section

private def certified_bank_readout
    {Original Earlier BeforeRetag Returned PointBits InverseBits : Type}
    [Fintype Original] [Fintype Earlier] [Fintype BeforeRetag] [Fintype Returned]
    [Fintype PointBits] [Fintype InverseBits] {R : Register}
    {input : ExecutionState Original R}
    {output : ExecutionState Returned R}
    (point : MeasuredColumnBlocks Original Earlier PointBits input)
    (inverse : MeasuredColumnBlocks Earlier BeforeRetag InverseBits point.output)
    {retag : BeforeRetag → Returned} {retagDecision : DecidableEq Returned}
    (join : output = @ExecutionState.mapClassical BeforeRetag Returned _ _ R retagDecision
      inverse.output retag) :
    MeasuredColumnBlocks Original Returned (PointBits × InverseBits) input where
  output := output
  decide := retagDecision
  record entry pair := retag (inverse.record (point.record entry pair.1) pair.2)
  operator entry pair :=
    inverse.operator (point.record entry pair.1) pair.2 * point.operator entry pair.1
  actual := Execution.recorded_point_then_inverse input point.output inverse.output output
    point.record inverse.record retag point.operator inverse.operator point.actual inverse.actual
    join

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
