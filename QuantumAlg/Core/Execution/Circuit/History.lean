/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Quantum.Query.Word.Execution
import all QuantumAlg.Core.Execution.Quantum.Gate.Operands.Execution
import all QuantumAlg.Core.Execution.Context.Layout.View.Laws

import all QuantumAlg.Core.Execution.State.History
import all QuantumAlg.Core.Execution.Control
import all QuantumAlg.Core.Execution.Classical.Iteration
import all QuantumAlg.Core.Execution.Classical.Pushforward.Unitary
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.Composition.History
import all QuantumAlg.Core.Execution.Composition.Parallel
import all QuantumAlg.Core.Execution.Composition.Embedding
import all QuantumAlg.Core.Execution.Interpret.Preserving

/-!
# History naturality of the single circuit interpreter

Every existing circuit commutes with an arbitrary function on its finite
input history while retaining the oracle state independently. The final store,
quantum/reference matrix, current oracle state and newly recorded
execution path are unchanged. Noninjective history functions retain the
actual sum of the identified density blocks. The proof follows the original
interpreter, including real allocation, branch selection and workspace exit.
-/

namespace QuantumAlg.Execution

noncomputable section

open scoped BigOperators

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- Boolean selection retains complete child histories under arbitrary old-history maps. -/
lemma conditionalPreserving_history {kind : ProblemKind} {pre post : RuntimeCtx kind}
    {Hidden LeftPath RightPath : Type} [Fintype Hidden] [Fintype LeftPath] [Fintype RightPath]
    {Reference : Register} (read : Store pre → Bool)
    (first : Preserving Hidden pre post Reference LeftPath)
    (second : Preserving Hidden pre post Reference RightPath)
    (firstNatural : ∀ {H K : Type} [Fintype H] [Fintype K]
      (state : State pre Reference (Hidden × H)) (update : H → K),
      (first (state.mapHistory (fun record => (record.1, update record.2)))).val =
        (first state).val.mapHistory
          (fun record => (record.1, (update record.2.1, record.2.2))))
    (secondNatural : ∀ {H K : Type} [Fintype H] [Fintype K]
      (state : State pre Reference (Hidden × H)) (update : H → K),
      (second (state.mapHistory (fun record => (record.1, update record.2)))).val =
        (second state).val.mapHistory
          (fun record => (record.1, (update record.2.1, record.2.2))))
    {H K : Type} [Fintype H] [Fintype K]
    (state : State pre Reference (Hidden × H)) (update : H → K) :
    (conditionalPreserving read first second
      (state.mapHistory (fun record => (record.1, update record.2)))).val =
      (conditionalPreserving read first second state).val.mapHistory
        (fun record => (record.1, (update record.2.1, record.2.2))) := by
  let selected : {A : Type} → [Fintype A] → Bool →
      State pre Reference (Hidden × A) →
        State post Reference (Hidden × (A × (LeftPath ⊕ RightPath))) :=
    fun {_} _ choice part => match choice with
      | true => (first part).val.mapHistory
          (fun history => (history.1, (history.2.1, Sum.inl history.2.2)))
      | false => (second part).val.mapHistory
          (fun history => (history.1, (history.2.1, Sum.inr history.2.2)))
  have selectedMass {A : Type} [Fintype A] (choice : Bool)
      (part : State pre Reference (Hidden × A)) :
      (selected choice part).mass = part.mass := by
    cases choice with
    | false => exact (State.mapHistory_mass _ _).trans (second part).property
    | true => exact (State.mapHistory_mass _ _).trans (first part).property
  have selectedNatural {A B : Type} [Fintype A] [Fintype B] (choice : Bool)
      (part : State pre Reference (Hidden × A)) (update : A → B) :
      selected choice (part.mapHistory (fun record => (record.1, update record.2))) =
        (selected choice part).mapHistory
          (fun record => (record.1, (update record.2.1, record.2.2))) := by
    cases choice with
    | false =>
        dsimp only [selected]
        rw [secondNatural]
        simp only [State.mapHistory_comp, Function.comp_def]
    | true =>
        dsimp only [selected]
        rw [firstNatural]
        simp only [State.mapHistory_comp, Function.comp_def]
  let parts (choice : Bool) :=
    selected choice (state.selectClassical (fun record => read record.1) choice)
  let resultMap : Hidden × (H × (LeftPath ⊕ RightPath)) →
      Hidden × (K × (LeftPath ⊕ RightPath)) :=
    fun record => (record.1, (update record.2.1, record.2.2))
  have total : ∑ choice, (parts choice).mass ≤ 1 := by
    simp only [parts, selectedMass, ExecutionState.sum_selectClassical_mass]
    exact state.mass_le_one
  have original : (conditionalPreserving read first second state).val =
      ExecutionState.finiteSum parts total := rfl
  have mappedTotal : ∑ choice, ((parts choice).mapHistory resultMap).mass ≤ 1 := by
    simpa only [State.mapHistory_mass] using total
  have mapped : (conditionalPreserving read first second
        (state.mapHistory (fun record => (record.1, update record.2)))).val =
      ExecutionState.finiteSum (fun choice => (parts choice).mapHistory resultMap)
        mappedTotal := by
    apply ExecutionState.ext
    intro result
    apply DensityOperator.ext
    change (∑ choice : Bool,
      ((selected choice
        ((state.mapHistory (fun record => (record.1, update record.2))).selectClassical
          (fun record => read record.1) choice)).block result).matrix) = _
    rw [ExecutionState.finiteSum_block_matrix]
    apply Finset.sum_congr rfl
    intro choice _
    have selectedInput :
        (state.mapHistory (fun record => (record.1, update record.2))).selectClassical
            (fun record => read record.1) choice =
          State.mapHistory (ctx := pre) (Reference := Reference)
            (state.selectClassical (fun record => read record.1) choice)
            (fun record => (record.1, update record.2)) := by
      apply ExecutionState.ext
      intro label
      apply DensityOperator.ext
      simp only [State.mapHistory, ExecutionState.selectClassical_block,
        apply_ite DensityOperator.matrix, DensityOperator.zero_matrix,
        ExecutionState.mapClassical_block_matrix]
      by_cases active : read label.1 = choice
      · simp only [active, ite_true]
        apply Finset.sum_congr rfl
        intro original _
        by_cases matching : (original.1, (original.2.1, update original.2.2)) = label
        · have sameStore : original.1 = label.1 := congrArg Prod.fst matching
          have selectedOriginal : read original.1 = choice := by
            rw [sameStore]
            exact active
          simp only [matching, ite_true, selectedOriginal]
        · simp only [matching, ite_false]
      · simp only [active, ite_false]
        symm
        apply Finset.sum_eq_zero
        intro original _
        by_cases matching : (original.1, (original.2.1, update original.2.2)) = label
        · have sameStore : original.1 = label.1 := congrArg Prod.fst matching
          have notSelectedOriginal : read original.1 ≠ choice := by
            rw [sameStore]
            exact active
          simp only [matching, ite_true, notSelectedOriginal, ite_false]
        · simp only [matching, ite_false]
    have actual := (congrArg (selected choice) selectedInput).trans
      (selectedNatural choice
        (state.selectClassical (fun record => read record.1) choice) update)
    exact congrArg (fun output => (output.block result).matrix) actual
  calc
    _ = ExecutionState.finiteSum (fun choice => (parts choice).mapHistory resultMap)
        mappedTotal := mapped
    _ = State.mapHistory (ExecutionState.finiteSum parts total) resultMap := by
      convert (ExecutionState.mapClassical_finiteSum parts total
        (fun record => (record.1, resultMap record.2))).symm using 1 <;>
        dsimp only [State.mapHistory] <;>
        congr! 2
      apply ExecutionState.ext
      intro label
      apply DensityOperator.ext
      simp only [ExecutionState.finiteSum, ExecutionState.mapClassical_block_matrix]
      apply Finset.sum_congr rfl
      intro index _
      apply Finset.sum_congr rfl
      intro entry _
      split_ifs <;> rfl
    _ = _ := congrArg (fun output => output.mapHistory resultMap) original.symm

end

end QuantumAlg.Execution

namespace QuantumAlg.Circuit

noncomputable section

open Execution
open scoped BigOperators

local instance {α : Type} : DecidableEq α := Classical.decEq α

private lemma iterate_history {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {allowAllocation : Bool}
    (body : Circuit model ctx ctx allowAllocation)
    (environment : model.Environment) (Reference : Register)
    (natural : ∀ {H K : Type} [Fintype H] [Fintype K]
      (state : State ctx Reference (model.HiddenState × H)) (update : H → K),
      body.execute environment Reference
        (state.mapHistory (fun record => (record.1, update record.2))) =
        (body.execute environment Reference state).mapHistory
          (fun record => (record.1, (update record.2.1, record.2.2))))
    (count : Nat) {H K : Type} [Fintype H] [Fintype K]
    (state : State ctx Reference (model.HiddenState × H)) (update : H → K) :
    (Circuit.iterate count body).execute environment Reference
      (state.mapHistory (fun record => (record.1, update record.2))) =
      ((Circuit.iterate count body).execute environment Reference state).mapHistory
        (fun record => (record.1, (update record.2.1, record.2.2))) := by
  induction count generalizing H K with
  | zero =>
      rw [execute_iterate_zero, execute_iterate_zero]
      simp only [State.mapHistory_comp, Function.comp_def]
  | succ count ih =>
      rw [execute_iterate_succ, natural,
        ih (body.execute environment Reference state) (fun record => (update record.1, record.2)),
        execute_iterate_succ]
      simp only [State.mapHistory_comp, Function.comp_def]

/-- Existing execution commutes with any finite history map, preserving its full actual path. -/
lemma execute_mapHistory {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    {allowAllocation : Bool}
    (code : Circuit model pre post allowAllocation)
    (environment : model.Environment) (Reference : Register)
    {H K : Type} [Fintype H] [Fintype K]
    (state : State pre Reference (model.HiddenState × H)) (update : H → K) :
    code.execute environment Reference
      (state.mapHistory (fun record => (record.1, update record.2))) =
      (code.execute environment Reference state).mapHistory
        (fun record => (record.1, (update record.2.1, record.2.2))) := by
  induction code generalizing Reference H K with
  | id =>
      dsimp only [execute, interpret, preserveService]
      rw [State.mapHistory_skip]
      simp only [State.mapHistory_comp, Function.comp_def]
      exact ExecutionState.executionState_mapClassical_congr _ rfl
  | classical application =>
      dsimp only [execute, interpret, preserveService]
      rw [State.mapHistory_nativeStep]
      simp only [State.mapHistory_comp, Function.comp_def]
      exact ExecutionState.executionState_mapClassical_congr _ rfl
  | classicalQuery application =>
      exact State.mapHistory_queryStep environment.classical application state update
  | unitary program =>
      dsimp only [execute, interpret, preserveService]
      rw [State.mapHistory_unitary]
      simp only [State.mapHistory_comp, Function.comp_def]
      exact ExecutionState.executionState_mapClassical_congr _ rfl
  | operandGate application =>
      dsimp only [execute, interpret, GateModel.Operands.execute, State.mapHistory]
      erw [ExecutionState.applyUnitary_mapClassical_instances (result := inferInstance)]
      simp only [ExecutionState.executionState_mapClassical_comp_instances
        (result := inferInstance), Function.comp_def]
      exact ExecutionState.executionState_mapClassical_congr _ rfl
  | wordQuery application =>
      dsimp only [execute, interpret, OracleModel.WordQuery.execute, State.mapHistory]
      erw [ExecutionState.applyUnitary_mapClassical_instances (result := inferInstance)]
      simp only [ExecutionState.executionState_mapClassical_comp_instances
        (result := inferInstance), Function.comp_def]
      exact ExecutionState.executionState_mapClassical_congr _ rfl
  | measureZ wire output =>
      dsimp only [execute, interpret, preserveService]
      rw [State.mapHistory_measureZ]
      simp only [State.mapHistory_comp, Function.comp_def]
      exact ExecutionState.executionState_mapClassical_congr _ rfl
  | retain _ key shape fresh =>
      dsimp only [execute, interpret, preserveService]
      rw [State.mapHistory_retain]
      simp only [State.mapHistory_comp, Function.comp_def]
      exact ExecutionState.executionState_mapClassical_congr _ rfl
  | prepareZero _ key layout fresh disjoint =>
      dsimp only [execute, interpret, preserveService]
      rw [State.mapHistory_prepare]
      simp only [State.mapHistory_comp, Function.comp_def]
      exact ExecutionState.executionState_mapClassical_congr _ rfl
  | seq first second firstIH secondIH =>
      rw [execute_seq, firstIH,
        secondIH environment Reference (first.execute environment Reference state)
          (fun record => (update record.1, record.2)),
        execute_seq]
      simp only [State.mapHistory_comp, Function.comp_def]
  | ifBit input whenTrue whenFalse trueIH falseIH =>
      exact conditionalPreserving_history (fun store => (store.read input).toBool)
        (fun original => interpret whenTrue environment Reference original)
        (fun original => interpret whenFalse environment Reference original)
        (fun {_ _} _ _ original update => trueIH environment Reference original update)
        (fun {_ _} _ _ original update => falseIH environment Reference original update)
        state update
  | ifOutcome input target whenEqual whenOther equalIH otherIH =>
      exact conditionalPreserving_history
        (fun store => decide ((store.read input).toFin = target))
        (fun original => interpret whenEqual environment Reference original)
        (fun original => interpret whenOther environment Reference original)
        (fun {_ _} _ _ original update => equalIH environment Reference original update)
        (fun {_ _} _ _ original update => otherIH environment Reference original update)
        state update
  | iterate count body bodyIH =>
      exact iterate_history body environment Reference
        (fun {_ _} _ _ original update => bodyIH environment Reference original update)
        count state update
  | workspace _ key shape fresh body bodyIH =>
      change State.popWorkspace key shape fresh
          (body.execute environment Reference
            ((state.mapHistory (fun record => (record.1, update record.2))).pushWorkspace
              key shape fresh)) =
        (State.popWorkspace key shape fresh
          (body.execute environment Reference (state.pushWorkspace key shape fresh))).mapHistory
            (fun record => (record.1, (update record.2.1, record.2.2)))
      rw [State.mapHistory_pushWorkspace, bodyIH,
        State.mapHistory_popWorkspace]
  | embed placement body bodyIH =>
      exact embedPreserving_history placement Reference
        (fun original => interpret body environment _ original)
        (fun {_ _} _ _ original update => bodyIH environment _ original update) state update
  | quantumLayoutView view body bodyIH =>
      change view.join (body.execute environment Reference
        (view.split (state.mapHistory (fun record => (record.1, update record.2))))) = _
      rw [view.split_mapHistory, bodyIH, view.join_mapHistory]
      rfl
  | parallelClassical join separate first second firstIH secondIH =>
      exact parallelPreserving_history join separate
        (fun original => interpret first
          ⟨environment.quantum, join.interpretationLeft environment.classical⟩ _ original)
        (fun original => interpret second
          ⟨environment.quantum, join.interpretationRight environment.classical⟩ _ original)
        (fun {_ _} _ _ original update => firstIH
          ⟨environment.quantum, join.interpretationLeft environment.classical⟩ _ original update)
        (fun {_ _} _ _ original update => secondIH
          ⟨environment.quantum, join.interpretationRight environment.classical⟩ _ original update)
        state update
  | parallelQuantum join separate first second firstIH secondIH =>
      exact parallelPreserving_history join separate
        (fun original => interpret first
          ⟨environment.quantum, join.interpretationLeft environment.classical⟩ _ original)
        (fun original => interpret second
          ⟨environment.quantum, join.interpretationRight environment.classical⟩ _ original)
        (fun {_ _} _ _ original update => firstIH
          ⟨environment.quantum, join.interpretationLeft environment.classical⟩ _ original update)
        (fun {_ _} _ _ original update => secondIH
          ⟨environment.quantum, join.interpretationRight environment.classical⟩ _ original update)
        state update

end

end QuantumAlg.Circuit
