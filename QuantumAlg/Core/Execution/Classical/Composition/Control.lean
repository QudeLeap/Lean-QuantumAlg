/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Composition
import all QuantumAlg.Core.Execution.Control

/-!
# Complete deterministic execution of two stored classical arms

The actual store chooses its Boolean partition. Both child programs and their
complete paths remain fixed; the result retains the original reference block,
persistent service state and prior history, including subnormalized inputs.
-/

namespace QuantumAlg.Circuit

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind} {allowAllocation : Bool}
  (environment : model.Environment)

/-- Embed one complete deterministic child path in its stored sum arm. -/
def conditionalClassicalStep
    (whenTrue whenFalse : Circuit model ctx ctx allowAllocation)
    (firstStep : Store ctx × model.HiddenState →
      (Store ctx × model.HiddenState) × whenTrue.Path)
    (secondStep : Store ctx × model.HiddenState →
      (Store ctx × model.HiddenState) × whenFalse.Path)
    (choice : Bool) (before : Store ctx × model.HiddenState) :
    (Store ctx × model.HiddenState) × (whenTrue.Path ⊕ whenFalse.Path) :=
  match choice with
  | true =>
      let result := firstStep before
      (result.1, Sum.inl result.2)
  | false =>
      let result := secondStep before
      (result.1, Sum.inr result.2)

private def conditionalClassicalPart
    (whenTrue whenFalse : Circuit model ctx ctx allowAllocation)
    {Reference : Register} {History : Type} [Fintype History]
    (choice : Bool) (part : State ctx Reference (model.HiddenState × History)) :
    State ctx Reference (model.HiddenState × (History × (whenTrue.Path ⊕ whenFalse.Path))) :=
  match choice with
  | true => (whenTrue.execute environment Reference part).mapHistory
      (fun history => (history.1, (history.2.1, Sum.inl history.2.2)))
  | false => (whenFalse.execute environment Reference part).mapHistory
      (fun history => (history.1, (history.2.1, Sum.inr history.2.2)))

private lemma execute_ifBit_classical_block
    (input : CInputRef ctx .bit)
    (whenTrue whenFalse : Circuit model ctx ctx allowAllocation)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (result : Store ctx × (model.HiddenState ×
      (History × (whenTrue.Path ⊕ whenFalse.Path)))) :
    (((Circuit.ifBit input whenTrue whenFalse).execute environment Reference state).block
      result).matrix =
      ∑ choice : Bool,
        ((conditionalClassicalPart environment whenTrue whenFalse choice
          (state.selectClassical (fun entry => (entry.1.read input).toBool) choice)).block
            result).matrix := rfl

/-- Actual stored bits select fixed deterministic children without discarding their paths. -/
lemma execute_ifBit_mapClassical
    (input : CInputRef ctx .bit)
    (whenTrue whenFalse : Circuit model ctx ctx allowAllocation)
    (firstStep : Store ctx × model.HiddenState →
      (Store ctx × model.HiddenState) × whenTrue.Path)
    (secondStep : Store ctx × model.HiddenState →
      (Store ctx × model.HiddenState) × whenFalse.Path)
    (firstEquation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (model.HiddenState × History)),
      whenTrue.execute environment Reference state = state.mapClassical (fun entry =>
        let result := firstStep (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))))
    (secondEquation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (model.HiddenState × History)),
      whenFalse.execute environment Reference state = state.mapClassical (fun entry =>
        let result := secondStep (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (Circuit.ifBit input whenTrue whenFalse).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := conditionalClassicalStep whenTrue whenFalse firstStep secondStep
          (entry.1.read input).toBool (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) := by
  have partEquation (choice : Bool)
      (part : State ctx Reference (model.HiddenState × History)) :
      conditionalClassicalPart environment whenTrue whenFalse choice part =
        part.mapClassical (fun entry =>
          let result := conditionalClassicalStep whenTrue whenFalse firstStep secondStep
            choice (entry.1, entry.2.1)
          (result.1.1, (result.1.2, (entry.2.2, result.2)))) := by
    cases choice with
    | false =>
        simp only [conditionalClassicalPart, secondEquation, State.mapHistory]
        rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
        exact ExecutionState.executionState_mapClassical_congr _ rfl
    | true =>
        simp only [conditionalClassicalPart, firstEquation, State.mapHistory]
        rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
        exact ExecutionState.executionState_mapClassical_congr _ rfl
  apply ExecutionState.ext
  intro result
  apply DensityOperator.ext
  rw [execute_ifBit_classical_block]
  simp only [partEquation, ExecutionState.mapClassical_block_matrix]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro entry _
  rw [Finset.sum_eq_single (entry.1.read input).toBool]
  · simp only [ExecutionState.selectClassical_block, ite_true]
  · intro choice _ different
    rw [ExecutionState.selectClassical_block, ite_eq_right (Ne.symm different)]
    simp only [DensityOperator.zero_matrix, ite_self]
  · intro absent
    exact (absent (Finset.mem_univ _)).elim

end

end QuantumAlg.Circuit
