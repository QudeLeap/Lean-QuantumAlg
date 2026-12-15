/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Quantum.Query.Word.Execution
import all QuantumAlg.Core.Execution.Quantum.Gate.Operands.Execution
import all QuantumAlg.Core.Execution.Quantum.HistorySelection
import all QuantumAlg.Core.Execution.Context.Layout.View.Laws
import all QuantumAlg.Core.Execution.State.History.Selection.Allocation

import all QuantumAlg.Core.Execution.Composition.History.Selection
import all QuantumAlg.Core.Execution.Control
import all QuantumAlg.Core.Execution.Classical.Branch.Laws
import all QuantumAlg.Core.Execution.Classical.Iteration
import all QuantumAlg.Core.Execution.Interpret.Laws

/-!
# Complete initial-history fibers of allocating and fixed native circuits

The equality follows the actual interpreter on arbitrary correlated inputs.
Physical Store, persistent services, external Reference and complete actual
paths remain in the state. Retained and quantum allocation, lexical workspace
entry and release preserve each fiber without a locality or product-state assumption.
-/

namespace QuantumAlg.Execution

noncomputable section

open scoped BigOperators

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- Selecting an earlier history fiber commutes with the actual Boolean store partition. -/
lemma conditionalPreserving_selectHistory {kind : ProblemKind} {pre post : RuntimeCtx kind}
    {Hidden LeftPath RightPath : Type} [Fintype Hidden] [Fintype LeftPath] [Fintype RightPath]
    {Reference : Register} (condition : Store pre → Bool)
    (first : Preserving Hidden pre post Reference LeftPath)
    (second : Preserving Hidden pre post Reference RightPath)
    (firstNatural : ∀ {H D : Type} [Fintype H] [DecidableEq D]
      (state : State pre Reference (Hidden × H)) (read : H → D) (selected : D),
      (first state).val.selectHistory (fun record => read record.2.1) selected =
        (first (state.selectHistory (fun record => read record.2) selected)).val)
    (secondNatural : ∀ {H D : Type} [Fintype H] [DecidableEq D]
      (state : State pre Reference (Hidden × H)) (read : H → D) (selected : D),
      (second state).val.selectHistory (fun record => read record.2.1) selected =
        (second (state.selectHistory (fun record => read record.2) selected)).val)
    {H D : Type} [Fintype H] [DecidableEq D]
    (state : State pre Reference (Hidden × H)) (read : H → D) (selected : D) :
    (conditionalPreserving condition first second state).val.selectHistory
        (fun record => read record.2.1) selected =
      (conditionalPreserving condition first second
        (state.selectHistory (fun record => read record.2) selected)).val := by
  let run : {A : Type} → [Fintype A] → Bool →
      State pre Reference (Hidden × A) →
        State post Reference (Hidden × (A × (LeftPath ⊕ RightPath))) :=
    fun {_} _ choice part => match choice with
      | true => (first part).val.mapHistory
          (fun history => (history.1, (history.2.1, Sum.inl history.2.2)))
      | false => (second part).val.mapHistory
          (fun history => (history.1, (history.2.1, Sum.inr history.2.2)))
  have runMass {A : Type} [Fintype A] (choice : Bool)
      (part : State pre Reference (Hidden × A)) :
      (run choice part).mass = part.mass := by
    cases choice with
    | false => exact (State.mapHistory_mass _ _).trans (second part).property
    | true => exact (State.mapHistory_mass _ _).trans (first part).property
  have runNatural {A B : Type} [Fintype A] [DecidableEq B] (choice : Bool)
      (part : State pre Reference (Hidden × A)) (read : A → B) (selected : B) :
      (run choice part).selectHistory (fun record => read record.2.1) selected =
        run choice (part.selectHistory (fun record => read record.2) selected) := by
    cases choice with
    | false =>
        dsimp only [run]
        rw [State.selectHistory_mapHistory]
        change ((second part).val.selectHistory
          (fun record => read record.2.1) selected).mapHistory _ = _
        rw [secondNatural]
    | true =>
        dsimp only [run]
        rw [State.selectHistory_mapHistory]
        change ((first part).val.selectHistory
          (fun record => read record.2.1) selected).mapHistory _ = _
        rw [firstNatural]
  let parts (choice : Bool) :=
    run choice (state.selectClassical (fun record => condition record.1) choice)
  have total : ∑ choice, (parts choice).mass ≤ 1 := by
    simp only [parts, runMass, ExecutionState.sum_selectClassical_mass]
    exact state.mass_le_one
  have original : (conditionalPreserving condition first second state).val =
      ExecutionState.finiteSum parts total := rfl
  apply ExecutionState.ext
  intro label
  apply DensityOperator.ext
  rw [original]
  change (((ExecutionState.finiteSum parts total).selectClassical
    (fun record => read record.2.2.1) selected).block label).matrix = _
  rw [ExecutionState.selectClassical_finiteSum_block_matrix]
  change (∑ choice : Bool,
    (((parts choice).selectHistory (fun record => read record.2.1) selected).block
      label).matrix) =
    ∑ choice : Bool,
      ((run choice
        ((state.selectHistory (fun record => read record.2) selected).selectClassical
          (fun record => condition record.1) choice)).block label).matrix
  apply Finset.sum_congr rfl
  intro choice _
  have commutes :
      State.selectHistory (ctx := pre) (Reference := Reference)
          (state.selectClassical (fun record => condition record.1) choice)
          (fun record => read record.2) selected =
        (state.selectHistory (fun record => read record.2) selected).selectClassical
          (fun record => condition record.1) choice :=
    ExecutionState.selectClassical_comm state
      (fun record => condition record.1) (fun record => read record.2.2) choice selected
  have partSelection :
      (parts choice).selectHistory (fun record => read record.2.1) selected =
        run choice
          ((state.selectHistory (fun record => read record.2) selected).selectClassical
            (fun record => condition record.1) choice) := by
    dsimp only [parts]
    rw [runNatural, commutes]
  exact congrArg (fun result => (result.block label).matrix) partSelection

end

end QuantumAlg.Execution

namespace QuantumAlg.Circuit

noncomputable section

open Execution
open scoped BigOperators

local instance {α : Type} : DecidableEq α := Classical.decEq α

private lemma iterate_selectHistory {model : ExecutionModel}
    {ctx : RuntimeCtx model.kind} {allowAllocation : Bool}
    (body : Circuit model ctx ctx allowAllocation)
    (environment : model.Environment) (Reference : Register)
    (natural : ∀ {H D : Type} [Fintype H] [DecidableEq D]
      (state : State ctx Reference (model.HiddenState × H)) (read : H → D) (selected : D),
      (body.execute environment Reference state).selectHistory
        (fun record => read record.2.1) selected =
        body.execute environment Reference (state.selectHistory
          (fun record => read record.2) selected))
    (count : Nat) {H D : Type} [Fintype H] [DecidableEq D]
    (state : State ctx Reference (model.HiddenState × H)) (read : H → D) (selected : D) :
    ((Circuit.iterate count body).execute environment Reference state).selectHistory
        (fun record => read record.2.1) selected =
      (Circuit.iterate count body).execute environment Reference
        (state.selectHistory (fun record => read record.2) selected) := by
  induction count generalizing H with
  | zero =>
      rw [Circuit.execute_iterate_zero, State.selectHistory_mapHistory]
      rfl
  | succ count ih =>
      rw [Circuit.execute_iterate_succ, State.selectHistory_mapHistory]
      erw [ih (body.execute environment Reference state) (fun record => read record.1)]
      rw [natural, Circuit.execute_iterate_succ]

private lemma execute_selectHistory_allocation {model : ExecutionModel}
    {pre post : RuntimeCtx model.kind} {allowAllocation : Bool}
    (code : Circuit model pre post allowAllocation)
    (environment : model.Environment) (Reference : Register)
    {H D : Type} [Fintype H] [DecidableEq D]
    (state : State pre Reference (model.HiddenState × H)) (read : H → D) (selected : D) :
    (code.execute environment Reference state).selectHistory
      (fun record => read record.2.1) selected =
      code.execute environment Reference (state.selectHistory
        (fun record => read record.2) selected) := by
  induction code generalizing Reference H D with
  | id =>
      dsimp only [execute, interpret, preserveService]
      rw [State.selectHistory_mapHistory]
      change (state.skip.selectHistory (fun record => read record.1.2) selected).mapHistory _ = _
      rw [State.selectHistory_skip state (fun record => read record.2) selected]
  | classical application =>
      dsimp only [execute, interpret, preserveService]
      rw [State.selectHistory_mapHistory]
      change ((nativeStep application state).selectHistory
        (fun record => read record.1.2) selected).mapHistory _ = _
      rw [State.selectHistory_nativeStep application state (fun record => read record.2) selected]
  | classicalQuery application =>
      exact State.selectHistory_queryStep environment.classical application state read selected
  | unitary program =>
      dsimp only [execute, interpret, preserveService]
      rw [State.selectHistory_mapHistory]
      change ((state.unitary (program.matrix environment.quantum)).selectHistory
        (fun record => read record.1.2) selected).mapHistory _ = _
      rw [State.selectHistory_unitary state (program.matrix environment.quantum)
        (fun record => read record.2) selected]
  | operandGate application =>
      dsimp only [execute, interpret, GateModel.Operands.execute, State.selectHistory]
      erw [@ExecutionState.mapClassical_selectClassical,
        @ExecutionState.selectClassical_applyUnitary]
      exact ExecutionState.executionState_mapClassical_congr _ rfl
  | wordQuery application =>
      dsimp only [execute, interpret, OracleModel.WordQuery.execute, State.selectHistory]
      erw [@ExecutionState.mapClassical_selectClassical,
        @ExecutionState.selectClassical_applyUnitary]
      exact ExecutionState.executionState_mapClassical_congr _ rfl
  | measureZ wire output =>
      dsimp only [execute, interpret, preserveService]
      rw [State.selectHistory_mapHistory]
      change ((state.measureZ wire output).selectHistory
        (fun record => read record.1.2) selected).mapHistory _ = _
      rw [State.selectHistory_measureZ state wire output (fun record => read record.2) selected]
  | retain _ key shape fresh =>
      dsimp only [execute, interpret, preserveService]
      rw [State.selectHistory_mapHistory]
      change ((state.retain key shape fresh).selectHistory
        (fun record => read record.1.2) selected).mapHistory _ = _
      rw [State.selectHistory_retain state key shape fresh
        (fun record => read record.2) selected]
  | prepareZero _ key layout fresh disjoint =>
      dsimp only [execute, interpret, preserveService]
      rw [State.selectHistory_mapHistory]
      change ((state.prepare key layout fresh disjoint (BasisPreparation.zero layout)).selectHistory
        (fun record => read record.1.2) selected).mapHistory _ = _
      rw [State.selectHistory_prepare state key layout fresh disjoint
        (BasisPreparation.zero layout) (fun record => read record.2) selected]
  | workspace _ key shape fresh body bodyIH =>
      change (State.popWorkspace key shape fresh
        (body.execute environment Reference (state.pushWorkspace key shape fresh))).selectHistory
          (fun record => read record.2.1) selected =
        State.popWorkspace key shape fresh (body.execute environment Reference
          ((state.selectHistory (fun record => read record.2) selected).pushWorkspace
            key shape fresh))
      rw [State.selectHistory_popWorkspace, bodyIH environment Reference,
        State.selectHistory_pushWorkspace]
  | seq first second firstIH secondIH =>
      rw [execute_seq, State.selectHistory_mapHistory]
      erw [secondIH environment Reference (first.execute environment Reference state)
        (fun record => read record.1) selected]
      rw [firstIH environment Reference state read selected, execute_seq]
  | ifBit input whenTrue whenFalse trueIH falseIH =>
      exact conditionalPreserving_selectHistory (fun store => (store.read input).toBool)
        (fun original => interpret whenTrue environment Reference original)
        (fun original => interpret whenFalse environment Reference original)
        (fun {_ _} _ _ original read selected =>
          trueIH environment Reference original read selected)
        (fun {_ _} _ _ original read selected =>
          falseIH environment Reference original read selected) state read selected
  | ifOutcome input target whenEqual whenOther equalIH otherIH =>
      exact conditionalPreserving_selectHistory
        (fun store => decide ((store.read input).toFin = target))
        (fun original => interpret whenEqual environment Reference original)
        (fun original => interpret whenOther environment Reference original)
        (fun {_ _} _ _ original read selected =>
          equalIH environment Reference original read selected)
        (fun {_ _} _ _ original read selected =>
          otherIH environment Reference original read selected) state read selected
  | iterate count body bodyIH =>
      exact iterate_selectHistory body environment Reference
        (fun {_ _} _ _ original read selected =>
          bodyIH environment Reference original read selected) count state read selected
  | embed placement body bodyIH =>
      exact embedPreserving_selectHistory placement Reference
        (fun original => interpret body environment _ original)
        (fun {_ _} _ _ original read selected =>
          bodyIH environment _ original read selected) state read selected
  | quantumLayoutView view body bodyIH =>
      change (view.join (body.execute environment Reference (view.split state))).selectHistory
        (fun record => read record.2.1) selected = _
      rw [← view.join_selectHistory, bodyIH environment, ← view.split_selectHistory]
      rfl
  | parallelClassical join separate first second firstIH secondIH =>
      exact parallelPreserving_selectHistory join separate
        (fun original => interpret first
          ⟨environment.quantum, join.interpretationLeft environment.classical⟩ _ original)
        (fun original => interpret second
          ⟨environment.quantum, join.interpretationRight environment.classical⟩ _ original)
        (fun {_ _} _ _ original read selected =>
          firstIH
          ⟨environment.quantum, join.interpretationLeft environment.classical⟩
          _ original read selected)
        (fun {_ _} _ _ original read selected =>
          secondIH
          ⟨environment.quantum, join.interpretationRight environment.classical⟩
          _ original read selected) state read selected
  | parallelQuantum join separate first second firstIH secondIH =>
      exact parallelPreserving_selectHistory join separate
        (fun original => interpret first
          ⟨environment.quantum, join.interpretationLeft environment.classical⟩ _ original)
        (fun original => interpret second
          ⟨environment.quantum, join.interpretationRight environment.classical⟩ _ original)
        (fun {_ _} _ _ original read selected =>
          firstIH
          ⟨environment.quantum, join.interpretationLeft environment.classical⟩
          _ original read selected)
        (fun {_ _} _ _ original read selected =>
          secondIH
          ⟨environment.quantum, join.interpretationRight environment.classical⟩
          _ original read selected) state read selected

/-- Every earlier-history fiber follows the same complete execution, including allocation. -/
lemma execute_selectHistory {model : ExecutionModel}
    {pre post : RuntimeCtx model.kind} {allowAllocation : Bool}
    (code : Circuit model pre post allowAllocation)
    (environment : model.Environment) (Reference : Register)
    {H D : Type} [Fintype H] [DecidableEq D]
    (state : State pre Reference (model.HiddenState × H)) (read : H → D) (selected : D) :
    (code.execute environment Reference state).selectHistory
      (fun record => read record.2.1) selected =
      code.execute environment Reference (state.selectHistory
        (fun record => read record.2) selected) :=
  execute_selectHistory_allocation code environment Reference state read selected

end

end QuantumAlg.Circuit
