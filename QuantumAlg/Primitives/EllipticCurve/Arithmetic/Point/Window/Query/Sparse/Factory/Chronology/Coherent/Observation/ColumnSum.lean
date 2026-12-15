/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Matrix
import all QuantumAlg.Core.Execution.Instrument.Observation
import all QuantumAlg.Util.Logic.Ite

/-! # Retained event entries from two exact columns on the same full record -/

namespace QuantumAlg.Execution

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.decEq

private def RecordedColumn {R : Register} (operator : HilbertOperator R)
    (input output : R.Index) (weight : ℂ) : Prop :=
  ∀ row, operator row input = if row = output then weight else 0

private lemma recorded_event_column_sum {R : Register} {Frequency Mask : Type}
    [Fintype Frequency] [Fintype Mask]
    (decision : DecidableEq R.Index) (effect : Effect R) (event : Frequency → Bool)
    (operator : Frequency → Mask → HilbertOperator R)
    (matrix : effect.matrix = ∑ frequency : Frequency, ∑ mask : Mask,
      (operator frequency mask).conjTranspose * (recordEventEffect R event frequency).matrix *
        operator frequency mask)
    (left right : R.Index) (lastLeft lastRight : Frequency → Mask → R.Index)
    (weightLeft weightRight : Frequency → Mask → ℂ)
    (leftColumn : ∀ frequency mask, RecordedColumn (operator frequency mask) left
      (lastLeft frequency mask) (weightLeft frequency mask))
    (rightColumn : ∀ frequency mask, RecordedColumn (operator frequency mask) right
      (lastRight frequency mask) (weightRight frequency mask)) :
    effect.matrix left right = ∑ frequency : Frequency, ∑ mask : Mask,
      letI : DecidableEq R.Index := decision
      if event frequency = true ∧ lastLeft frequency mask = lastRight frequency mask then
        star (weightLeft frequency mask) * weightRight frequency mask else 0 := by
  rw [matrix]
  simp only [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro frequency _
  apply Finset.sum_congr rfl
  intro mask _
  change ((operator frequency mask).conjTranspose *
    (if event frequency = true then Effect.one R else Effect.zero R).matrix *
      operator frequency mask) left right = _
  let matrixEntry := event_column_cross (operator frequency mask) (event frequency) left right
    (lastLeft frequency mask) (lastRight frequency mask) (weightLeft frequency mask)
    (weightRight frequency mask) (leftColumn frequency mask) (rightColumn frequency mask)
  exact matrixEntry.trans (ite_decisions_irrel _ _ _ _)

end

end QuantumAlg.Execution
