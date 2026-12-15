/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Complete.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Coefficient.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Sub.Resources
import all QuantumAlg.Components.Classical.Modular.NativePower.Resources
import all QuantumAlg.Core.Base.Accounting.ResourcePool
import Mathlib.Algebra.BigOperators.Fin
import Lean.Elab.Tactic.Omega

/-! # A common event allowance for the two runtime affine tails -/

namespace QuantumAlg.ClassicalRoutines.Modular.NativePower

open Execution

/-- The three native slots of a modular product, including the final reduction. -/
lemma multiplyEnvelope_card (model : ExecutionModel) [BitWord.Selected model] (width : Nat) :
    (multiplyEnvelope model width).card = 3 := by
  simp only [multiplyEnvelope, Multiset.card_add]
  rfl

end QuantumAlg.ClassicalRoutines.Modular.NativePower

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime

open Execution Field.Native.Shared Modular.NativePower

noncomputable section

variable (model : ExecutionModel) [BitWord.Selected model] (width : Nat)

/-- The actual four subtractions, three products and result pack accompany one inverse. -/
lemma affineEnvelope_card_le : (affineEnvelope model width).card ≤ 30 * width + 104 := by
  have coefficient := sharedCoefficientEnvelope_card_le model width
  have sub : (ResourcePool.ofList (subTrace model width)).card = 6 := rfl
  simp only [affineEnvelope, affineStageEnvelope, Fin.sum_univ_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.sum_univ_zero, add_zero, Multiset.card_add,
    multiplyEnvelope_card, sub]
  change _ + (3 + (3 + (6 + (6 + (6 + (3 + (6 + 1))))))) ≤ _
  omega

/-- Doubling has the same final nine stages and six additional arithmetic stages. -/
lemma doublingEnvelope_card_le : (doublingEnvelope model width).card ≤ 30 * width + 128 := by
  have tail := affineEnvelope_card_le model width
  have add : (ResourcePool.ofList (addTrace model width)).card = 5 := rfl
  simp only [doublingEnvelope, doublingStageEnvelope, Fin.sum_univ_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.sum_univ_zero, add_zero, Multiset.card_add,
    multiplyEnvelope_card, add]
  change 3 + (5 + (5 + (1 + (5 + (5 + _))))) ≤ _
  omega

/-- The two dispatch arms share the exact same affine allowance, including its XGCD. -/
private lemma affine_le_doubling : affineEnvelope model width ≤ doublingEnvelope model width := by
  simp only [doublingEnvelope, doublingStageEnvelope, Fin.sum_univ_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.sum_univ_zero, add_zero]
  rw [ResourcePool.le_iff_count]
  intro event
  simp only [ResourcePool.count_add]
  omega

/-- Pay each repeated alternative once and include both subtractions of the generic arm. -/
private lemma dispatch_le :
    additionBranchEnvelope model width ≤
      additionArmEnvelope model width .leftInfinity +
        (additionArmEnvelope model width .vertical +
          (ResourcePool.ofList (subTrace model width) +
            (ResourcePool.ofList (subTrace model width) + doublingEnvelope model width))) := by
  rw [ResourcePool.le_iff_count]
  intro event
  have tail := (ResourcePool.le_iff_count.mp (affine_le_doubling model width)) event
  simp only [additionBranchEnvelope, caseMaximum, additionArmEnvelope, genericEnvelope,
    ResourcePool.count_max, ResourcePool.count_add, Nat.max_eq_max]
  omega

/-- A stored-modulus addition has one common envelope for every dispatch outcome. -/
lemma additionEnvelope_card_le : (additionEnvelope model width).card ≤ 30 * width + 148 := by
  have branch := Multiset.card_le_card (dispatch_le model width)
  simp only [Multiset.card_add] at branch
  change (additionBranchEnvelope model width).card ≤
    1 + (2 + (6 + (6 + (doublingEnvelope model width).card))) at branch
  rw [additionEnvelope, Multiset.card_add]
  change 5 + (additionBranchEnvelope model width).card ≤ _
  have doubling := doublingEnvelope_card_le model width
  omega

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime
