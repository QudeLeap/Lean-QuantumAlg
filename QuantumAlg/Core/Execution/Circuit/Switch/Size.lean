/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Circuit.Switch
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Core.Execution.Circuit.Switch
import all QuantumAlg.Core.Execution.Circuit.Size
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Static size of finite selection

A switch stores every arm and one comparison for each arm except the last.
The exact count includes unselected arms, independently of the value read at execution.
-/

namespace QuantumAlg.Circuit

open scoped BigOperators

variable {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
  {allowAllocation : Bool} {dimension : ℕ+}

private lemma switchWithTargets_size (input : CInputRef pre (.finite dimension))
    (arms : Fin dimension → Circuit model pre post allowAllocation) (remaining : Nat)
    (targets : Fin (remaining + 1) → Fin dimension) :
    (switchWithTargets input arms remaining targets).size =
      remaining + ∑ index, (arms (targets index)).size := by
  induction remaining with
  | zero => simp [switchWithTargets]
  | succ remaining induction =>
      change 1 + (arms (targets 0)).size +
        (switchWithTargets input arms remaining (fun index => targets index.succ)).size = _
      rw [induction, Fin.sum_univ_succ (fun index => (arms (targets index)).size)]
      omega

/-- The complete tree contains all arms and one fewer comparison than arms. -/
public lemma switch_size (input : CInputRef pre (.finite dimension))
    (arms : Fin dimension → Circuit model pre post allowAllocation) :
    (switch input arms).size = (dimension : Nat) - 1 + ∑ index, (arms index).size := by
  rw [switch, switchWithTargets_size,
    Equiv.sum_comp (switchIndexEquiv dimension) (fun index => (arms index).size)]

/-- A uniform allowance reserves the complete size of every stored arm. -/
public lemma switch_size_le (input : CInputRef pre (.finite dimension))
    (arms : Fin dimension → Circuit model pre post allowAllocation) (limit : Nat)
    (bounded : ∀ index, (arms index).size ≤ limit) :
    (switch input arms).size ≤ (dimension : Nat) - 1 + dimension * limit := by
  rw [switch_size]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _index : Fin dimension, limit := Finset.sum_le_sum (fun index _ => bounded index)
    _ = _ := by simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]

end QuantumAlg.Circuit
