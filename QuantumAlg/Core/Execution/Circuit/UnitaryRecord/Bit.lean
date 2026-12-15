/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord
import all QuantumAlg.Core.Execution.Classical.Composition.Control.Record
import all QuantumAlg.Core.Execution.Selected.Bit
import all QuantumAlg.Core.Execution.Control
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-!
# Exact unitary records through two fixed conditional arms

The existing canonical conditional record is combined with the original
interpreter. Actual children may update the complete caller Store. Their
proved equations retain service state, every path and external correlation;
no Store-derived program or new operation is constructed by these lemmas.
-/

namespace QuantumAlg.Circuit
open Execution
noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A
open scoped BigOperators

private def conditionalPart {before after : RuntimeCtx .quantum}
    {Hidden Left Right H : Type} [Fintype Hidden] [Fintype Left] [Fintype Right] [Fintype H]
    {Reference : Register}
    (first : Preserving Hidden before after Reference Left)
    (second : Preserving Hidden before after Reference Right)
    (choice : Bool) (part : State before Reference (Hidden × H)) :
    State after Reference (Hidden × (H × (Left ⊕ Right))) :=
  match choice with
  | true => (first part).val.mapHistory
      (fun history => (history.1, (history.2.1, Sum.inl history.2.2)))
  | false => (second part).val.mapHistory
      (fun history => (history.1, (history.2.1, Sum.inr history.2.2)))

private lemma conditional_blocks {before after : RuntimeCtx .quantum}
    {Hidden Left Right H : Type} [Fintype Hidden] [Fintype Left] [Fintype Right] [Fintype H]
    {Reference : Register} (read : Store before → Bool)
    (first : Preserving Hidden before after Reference Left)
    (second : Preserving Hidden before after Reference Right)
    (state : State before Reference (Hidden × H))
    (result : Store after × (Hidden × (H × (Left ⊕ Right)))) :
    (((conditionalPreserving read first second state).val).block result).matrix =
      ∑ choice : Bool,
        ((conditionalPart first second choice
          (state.selectClassical (fun entry => read entry.1) choice)).block result).matrix := rfl

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum} {allocation : Bool}
  (first second : Circuit (.quantum gates oracles operations services) ctx ctx allocation)
  (input : CInputRef ctx .bit)
  (firstRecord : Store ctx → Store ctx × first.Path)
  (secondRecord : Store ctx → Store ctx × second.Path)
  (firstOperator secondOperator : Store ctx → UnitaryOperator ctx.register)
  (environment : (ExecutionModel.quantum gates oracles operations services).Environment)

private def conditionalStoreRecord {Left Right : Type}
    (read : Store ctx → Bool) (firstStep : Store ctx → Store ctx × Left)
    (secondStep : Store ctx → Store ctx × Right) (store : Store ctx) :
    Store ctx × (Left ⊕ Right) :=
  if read store then
    let result := firstStep store
    (result.1, Sum.inl result.2)
  else
    let result := secondStep store
    (result.1, Sum.inr result.2)

/-- One exact equation for the shared actual fixed-arm interpreter. -/
private lemma conditional_storeUnitaryRecord (read : Store ctx → Bool)
    (firstEquation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      Circuit.ExecutesStoreUnitaryRecord first firstRecord firstOperator
        environment Reference state)
    (secondEquation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      Circuit.ExecutesStoreUnitaryRecord second secondRecord secondOperator
        environment Reference state)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (conditionalPreserving read (Execution.interpret first environment Reference)
      (Execution.interpret second environment Reference) state).val =
      (state.applyUnitary (fun entry => UnitaryOperator.prodTensor
        (if read entry.1 then firstOperator entry.1 else secondOperator entry.1)
        (1 : UnitaryOperator Reference))).mapClassical (fun entry =>
          let actual := conditionalStoreRecord read firstRecord secondRecord entry.1
          (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  have piece (choice : Bool) (part : State ctx Reference (services.HiddenState × History)) :
      conditionalPart (Execution.interpret first environment Reference)
        (Execution.interpret second environment Reference) choice part =
      (part.applyUnitary (fun entry => UnitaryOperator.prodTensor
        (if choice then firstOperator entry.1 else secondOperator entry.1)
        (1 : UnitaryOperator Reference))).mapClassical (fun entry =>
          if choice then
            let next := firstRecord entry.1
            (next.1, (entry.2.1, (entry.2.2, Sum.inl next.2)))
          else
            let next := secondRecord entry.1
            (next.1, (entry.2.1, (entry.2.2, Sum.inr next.2)))) := by
    cases choice with
    | false =>
      change (second.execute environment Reference part).mapHistory
        (fun history => (history.1, (history.2.1,
          (Sum.inr history.2.2 : first.Path ⊕ second.Path)))) = _
      rw [secondEquation Reference part]
      simp only [State.mapHistory, Bool.false_eq_true, ↓reduceIte]
      erw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
      exact ExecutionState.executionState_mapClassical_congr _ rfl
    | true =>
      change (first.execute environment Reference part).mapHistory
        (fun history => (history.1, (history.2.1,
          (Sum.inl history.2.2 : first.Path ⊕ second.Path)))) = _
      rw [firstEquation Reference part]
      simp only [State.mapHistory, ↓reduceIte]
      erw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
      exact ExecutionState.executionState_mapClassical_congr _ rfl
  apply ExecutionState.ext
  intro result
  apply DensityOperator.ext
  have outer := conditional_blocks read
    (Execution.interpret first environment Reference)
    (Execution.interpret second environment Reference)
    state result
  refine outer.trans ?_
  simp only [piece, ExecutionState.mapClassical_block_matrix, ExecutionState.applyUnitary_block]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro entry _
  rw [Finset.sum_eq_single (read entry.1)]
  · simp only [ExecutionState.selectClassical_block, ite_true]
    cases choice : read entry.1 <;>
      simp only [conditionalStoreRecord, choice, Bool.false_eq_true, ↓reduceIte]
  · intro choice _ different
    rw [ExecutionState.selectClassical_block, ite_eq_right (Ne.symm different)]
    simp only [DensityOperator.applyUnitary_matrix, DensityOperator.zero_matrix,
      Matrix.mul_zero, Matrix.zero_mul, ite_self]
  · intro absent
    exact False.elim (absent (Finset.mem_univ _))

/-- The two actual child equations determine the complete conditional record.
The stored input bit selects the child on each original block. All actual
Store writes, service state, prior History and arbitrary Reference remain. -/
lemma execute_ifBitStoreUnitaryRecord
    (firstEquation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      Circuit.ExecutesStoreUnitaryRecord first firstRecord firstOperator
        environment Reference state)
    (secondEquation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      Circuit.ExecutesStoreUnitaryRecord second secondRecord secondOperator
        environment Reference state)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (.ifBit input first second)
      (ifBitStoreRecord input first second firstRecord secondRecord)
      (fun store => if (store.read input).toBool then firstOperator store
        else secondOperator store) environment Reference state := by
  unfold Circuit.ExecutesStoreUnitaryRecord
  rw [execute_ifBit]
  have actual := conditional_storeUnitaryRecord first second firstRecord secondRecord firstOperator
    secondOperator environment (fun store => (store.read input).toBool)
    firstEquation secondEquation Reference state
  refine actual.trans ?_
  exact @ExecutionState.executionState_mapClassical_congr _ _ _ _ _ _ _ _ _ _ rfl

/-- The fixed finite-outcome comparison records the exact same branch of the interpreter. -/
lemma execute_ifOutcomeStoreUnitaryRecord {dimension : ℕ+}
    (outcome : CInputRef ctx (.finite dimension)) (target : Fin dimension)
    (firstEquation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      Circuit.ExecutesStoreUnitaryRecord first firstRecord firstOperator
        environment Reference state)
    (secondEquation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      Circuit.ExecutesStoreUnitaryRecord second secondRecord secondOperator
        environment Reference state)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord
      (Circuit.ifOutcome (model := .quantum gates oracles operations services)
        (pre := ctx) (post := ctx) outcome target first second)
      (conditionalStoreRecord (fun store => decide ((store.read outcome).toFin = target))
        firstRecord secondRecord)
      (fun store => if decide ((store.read outcome).toFin = target) then firstOperator store
        else secondOperator store) environment Reference state := by
  unfold Circuit.ExecutesStoreUnitaryRecord
  rw [execute_ifOutcome]
  have actual := conditional_storeUnitaryRecord first second firstRecord secondRecord firstOperator
    secondOperator environment (fun store => decide ((store.read outcome).toFin = target))
      firstEquation secondEquation Reference state
  refine actual.trans ?_
  exact @ExecutionState.executionState_mapClassical_congr _ _ _ _ _ _ _ _ _ _ rfl

end
end QuantumAlg.Circuit
