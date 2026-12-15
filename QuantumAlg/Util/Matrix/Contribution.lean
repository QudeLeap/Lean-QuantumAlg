/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import all QuantumAlg.Util.Logic.Ite

/-! # Congruence of one complete conditional matrix contribution

The record carrier is arbitrary. Equal records and equal operators preserve
the contribution at any selected record and weight matrix, with either actual
equality decision. No execution, support or state hypothesis is involved.
-/

@[expose] public section

namespace QuantumAlg.MatrixFibers

/-- Equal complete records and operators preserve every conditional matrix contribution. -/
lemma retained_contribution_congr {Record Index : Type*} [Fintype Index]
    {leftRecord rightRecord : Record} {left right : Matrix Index Index ℂ}
    (recordEquation : leftRecord = rightRecord) (operatorEquation : left = right)
    (weight : Matrix Index Index ℂ) (result : Record)
    {leftDecision : Decidable (leftRecord = result)}
    {rightDecision : Decidable (rightRecord = result)} :
    @ite (Matrix Index Index ℂ) (leftRecord = result) leftDecision
        (left * weight * left.conjTranspose) 0 =
      @ite (Matrix Index Index ℂ) (rightRecord = result) rightDecision
        (right * weight * right.conjTranspose) 0 := by
  cases recordEquation
  cases operatorEquation
  exact ite_congr_with_decisions _ _ _ _ _ _ rfl

end QuantumAlg.MatrixFibers
