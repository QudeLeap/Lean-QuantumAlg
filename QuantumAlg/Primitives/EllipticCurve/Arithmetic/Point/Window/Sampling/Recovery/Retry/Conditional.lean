/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.Switch
import all QuantumAlg.Core.Execution.Classical.Composition.Control

/-! # The actual stored-bit retry guard on one existing subnormalized fiber -/

namespace QuantumAlg.Circuit

noncomputable section

open Execution
open scoped BigOperators

private lemma selectClassical_bool_twice {Label : Type} [Fintype Label] {R : Register}
    (state : ExecutionState Label R) (read : Label → Bool) (first second : Bool) :
    (state.selectClassical read first).selectClassical read second =
      if first = second then state.selectClassical read first else ExecutionState.zero := by
  by_cases same : first = second
  · subst second
    rw [ite_eq_left rfl]
    apply ExecutionState.ext
    intro entry
    rw [ExecutionState.selectClassical_block]
    by_cases includes : read entry = first
    · rw [ite_eq_left includes]
    · rw [ite_eq_right includes, ExecutionState.selectClassical_block, ite_eq_right includes]
  · rw [ite_eq_right same]
    apply ExecutionState.ext
    intro entry
    rw [ExecutionState.selectClassical_block, ExecutionState.zero_block]
    by_cases includes : read entry = second
    · have different : read entry ≠ first := fun eq => same (eq.symm.trans includes)
      rw [ite_eq_left includes, ExecutionState.selectClassical_block, ite_eq_right different]
    · rw [ite_eq_right includes]

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind} {Reference : Register}
  {allowAllocation : Bool} {History : Type} [Fintype History]

/-- The fixed guard executes just the matching existing child on a selected input fiber. -/
private lemma ifBit_execute_on_fiber (environment : model.Environment)
    (input : CInputRef ctx .bit)
    (whenTrue whenFalse : Circuit model ctx ctx allowAllocation)
    (state : State ctx Reference (model.HiddenState × History)) (wanted : Bool) :
    let part := state.selectClassical (fun entry => (entry.1.read input).toBool) wanted
    (Circuit.ifBit input whenTrue whenFalse).execute environment Reference part =
      conditionalClassicalPart environment whenTrue whenFalse wanted part := by
  dsimp only
  let read := fun entry : Store ctx × (model.HiddenState × History) =>
    (entry.1.read input).toBool
  let part := state.selectClassical read wanted
  let arm := conditionalClassicalPart (Reference := Reference) (History := History)
    environment whenTrue whenFalse
  apply ExecutionState.ext
  intro entry
  apply DensityOperator.ext
  have path := execute_ifBit_classical_block environment input whenTrue whenFalse part entry
  rw [path]
  change (∑ choice : Bool, ((arm choice (part.selectClassical read choice)).block entry).matrix) =
    ((arm wanted part).block entry).matrix
  dsimp only [part]
  simp only [selectClassical_bool_twice, Fintype.sum_bool]
  cases wanted <;>
    simp only [arm, conditionalClassicalPart, Bool.false_eq_true, Bool.true_eq_false,
      ite_false, ite_true, switch_execute_zero, switch_mapHistory_zero,
      ExecutionState.zero_block, DensityOperator.zero_matrix, zero_add, add_zero]

end

end QuantumAlg.Circuit
