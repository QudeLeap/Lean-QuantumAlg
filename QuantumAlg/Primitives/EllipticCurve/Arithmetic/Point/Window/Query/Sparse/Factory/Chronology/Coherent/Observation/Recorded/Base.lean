/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.Column.Blocks
import all QuantumAlg.Core.Execution.State.Blocks

/-! # Deterministic record changes and exact source equality for the existing kernel shape -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open scoped BigOperators

noncomputable section

private structure AlignedMeasuredColumn {C D Outcome : Type}
    [Fintype C] [Fintype D] [Fintype Outcome] {R : Register}
    (start : ExecutionState C R) (finish : ExecutionState D R) where
  kernel : MeasuredColumnBlocks C D Outcome start
  exactOutput : kernel.output = finish

private def certify_kernel_output {C D Outcome : Type}
    [Fintype C] [Fintype D] [Fintype Outcome] {R : Register}
    {start : ExecutionState C R} {finish : ExecutionState D R}
    (kernel : MeasuredColumnBlocks C D Outcome start) (actual : kernel.output = finish) :
    AlignedMeasuredColumn (Outcome := Outcome) start finish where
  kernel := kernel
  exactOutput := actual

private def measured_classical_map {Prior After : Type} [Fintype Prior] [Fintype After]
    {R : Register} (source : ExecutionState Prior R) (whereTo : Prior → After) :
    MeasuredColumnBlocks Prior After Unit source where
  output := @ExecutionState.mapClassical Prior After _ _ R (Classical.decEq _) source whereTo
  decide := Classical.decEq _
  record entry _ := whereTo entry
  operator _ _ := 1
  actual result := by
    have moved := congrFun (mapClassicalBlocks_actual (decision := Classical.decEq _)
      source whereTo) result
    refine moved.trans ?_
    simp only [mapClassicalBlocks, Fintype.sum_unique, Matrix.one_mul, Matrix.conjTranspose_one,
      Matrix.mul_one]

private def change_kernel_source {Prior After Outcome : Type}
    [Fintype Prior] [Fintype After] [Fintype Outcome] {R : Register}
    {first last : ExecutionState Prior R} (same : first = last)
    (kernel : MeasuredColumnBlocks Prior After Outcome last) :
    MeasuredColumnBlocks Prior After Outcome first := by
  cases same
  exact kernel

private lemma change_kernel_source_output {Prior After Outcome : Type}
    [Fintype Prior] [Fintype After] [Fintype Outcome] {R : Register}
    {first last : ExecutionState Prior R} (same : first = last)
    (kernel : MeasuredColumnBlocks Prior After Outcome last) :
    (change_kernel_source same kernel).output = kernel.output := by
  cases same
  rfl

private lemma change_kernel_source_operator {Prior After Outcome : Type}
    [Fintype Prior] [Fintype After] [Fintype Outcome] {R : Register}
    {first last : ExecutionState Prior R} (same : first = last)
    (kernel : MeasuredColumnBlocks Prior After Outcome last) :
    (change_kernel_source same kernel).operator = kernel.operator := by
  cases same
  rfl

private lemma change_kernel_source_record {Prior After Outcome : Type}
    [Fintype Prior] [Fintype After] [Fintype Outcome] {R : Register}
    {first last : ExecutionState Prior R} (same : first = last)
    (kernel : MeasuredColumnBlocks Prior After Outcome last) :
    (change_kernel_source same kernel).record = kernel.record := by
  cases same
  rfl

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
