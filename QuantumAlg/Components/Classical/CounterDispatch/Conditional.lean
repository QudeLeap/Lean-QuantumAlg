/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.CounterDispatch.Frame
import all QuantumAlg.Core.Execution.Control
import all QuantumAlg.Core.Execution.Circuit.Reference.Spectator

/-!
# A genuinely selected arbitrary quantum child on one complete supported bit fiber

The children remain the supplied fixed Circuits and execute on their complete
CQ input states. The bit is fixed only as a property of positive input blocks;
there is no replacement of a quantum body by a classical evaluator. Reference
blocks, hidden state and every old history label remain in the equation.
-/

namespace QuantumAlg.ClassicalRoutines.CounterDispatch

open Execution
open scoped BigOperators

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

private lemma select_of_fixed {C D : Type} [Fintype C] [DecidableEq D]
    {R : Register} (state : ExecutionState C R) (read : C → D) (value selected : D)
    (fixed : ∀ entry, 0 < (state.block entry).mass → read entry = value) :
    state.selectClassical read selected =
      if value = selected then state else ExecutionState.zero := by
  by_cases same : value = selected
  · rw [ite_eq_left same]
    apply ExecutionState.ext
    intro entry
    by_cases positive : 0 < (state.block entry).mass
    · rw [ExecutionState.selectClassical_block, fixed entry positive, same, ite_eq_left rfl]
    · have empty := state.block_eq_zero_of_mass_eq_zero entry
        (le_antisymm (le_of_not_gt positive) (state.block entry).mass_nonneg)
      simp only [ExecutionState.selectClassical_block, empty, ite_self]
  · rw [ite_eq_right same]
    apply ExecutionState.ext
    intro entry
    by_cases positive : 0 < (state.block entry).mass
    · rw [ExecutionState.selectClassical_block, fixed entry positive, ite_eq_right same]
      rfl
    · have empty := state.block_eq_zero_of_mass_eq_zero entry
        (le_antisymm (le_of_not_gt positive) (state.block entry).mass_nonneg)
      simp only [ExecutionState.selectClassical_block, empty, ite_self, ExecutionState.zero_block]

private lemma execute_zero {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    {allowAllocation : Bool} (code : Circuit model pre post allowAllocation)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History] :
    code.execute environment Reference
      (ExecutionState.zero : State pre Reference (model.HiddenState × History)) =
        ExecutionState.zero := by
  apply ExecutionState.ext
  intro entry
  have bound := (code.execute environment Reference
    (ExecutionState.zero : State pre Reference (model.HiddenState × History))).block_mass_le entry
  rw [Circuit.execute_mass, ExecutionState.zero_mass] at bound
  exact DensityOperator.eq_zero_of_mass_eq_zero _
    (le_antisymm bound (DensityOperator.mass_nonneg _))

private lemma mapHistory_zero {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference : Register} {H K : Type} [Fintype H] [Fintype K] (update : H → K) :
    State.mapHistory (ctx := ctx) (Reference := Reference)
      (ExecutionState.zero : State ctx Reference H) update = ExecutionState.zero := by
  apply ExecutionState.ext
  intro entry
  apply DensityOperator.ext
  simp only [State.mapHistory, ExecutionState.mapClassical_block_matrix,
    ExecutionState.zero_block, DensityOperator.zero_matrix, ite_self, Finset.sum_const_zero]

/-- On a supported actual bit fiber, exactly the corresponding stored quantum child executes. -/
lemma conditional_execute_fixed {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {allowAllocation : Bool} (input : CInputRef ctx .bit)
    (first second : Circuit model ctx ctx allowAllocation)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (value : Bool) (state : State ctx Reference (model.HiddenState × History))
    (fixed : ∀ entry, 0 < (state.block entry).mass → (entry.1.read input).toBool = value) :
    (Circuit.ifBit input first second).execute environment Reference state =
      match value with
      | true => (first.execute environment Reference state).mapHistory
          (fun record => (record.1, (record.2.1, Sum.inl record.2.2)))
      | false => (second.execute environment Reference state).mapHistory
          (fun record => (record.1, (record.2.1, Sum.inr record.2.2))) := by
  have selection (choice : Bool) := select_of_fixed state
    (fun entry => (entry.1.read input).toBool) value choice fixed
  apply ExecutionState.ext
  intro result
  apply DensityOperator.ext
  change (∑ choice : Bool,
    ((match choice with
      | true => (first.execute environment Reference
          (state.selectClassical (fun entry => (entry.1.read input).toBool) choice)).mapHistory
            (fun record => (record.1, (record.2.1, Sum.inl record.2.2)))
      | false => (second.execute environment Reference
          (state.selectClassical (fun entry => (entry.1.read input).toBool) choice)).mapHistory
            (fun record => (record.1, (record.2.1, Sum.inr record.2.2)))).block result).matrix) = _
  simp only [selection, Fintype.sum_bool]
  cases value <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true,
      execute_zero, mapHistory_zero, ExecutionState.zero_block, DensityOperator.zero_matrix,
      add_zero, zero_add]

end

end QuantumAlg.ClassicalRoutines.CounterDispatch
