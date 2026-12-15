/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Quantum.Query.Word.Execution
import all QuantumAlg.Core.Execution.Quantum.Gate.Operands.Execution
import all QuantumAlg.Core.Execution.Context.Layout.View.Laws

import all QuantumAlg.Core.Execution.State.Coordinates
import all QuantumAlg.Core.Execution.Reference.Unitary
import all QuantumAlg.Core.Execution.Preparation.Laws
import all QuantumAlg.Core.Execution.Classical.Iteration
import all QuantumAlg.Core.Execution.Classical.Workspace
import all QuantumAlg.Core.Execution.Composition.Reference
import all QuantumAlg.Core.Execution.Composition.Parallel
import all QuantumAlg.Core.Execution.Composition.Embedding
import all QuantumAlg.Core.Execution.Interpret.Preserving
import all QuantumAlg.Core.Execution.Control

/-!
# Reference basis naturality of actual circuit execution

Changing only the external reference coordinates commutes with every existing
instruction. Complete classical blocks, actual storage updates and the original
finite execution paths are retained. The proof follows the same interpreter;
no product-state, nonempty-reference or support assumption is imposed
[dW19, qcnotes.tex:5381,5405,5409,8071].
-/

namespace QuantumAlg

noncomputable section

open Execution

local instance {α : Type} : DecidableEq α := Classical.decEq α

namespace ExecutionState

private lemma reference_map {A B : Type} [Fintype A] [Fintype B] {R S : Register}
    (leftDecision rightDecision : DecidableEq B) (state : ExecutionState A R)
    (basis : R.Index ≃ S.Index) (update : A → B) :
    @ExecutionState.mapClassical A B _ _ S leftDecision (state.reindex (S := S) basis) update =
      (@ExecutionState.mapClassical A B _ _ R rightDecision state update).reindex
        (S := S) basis := by
  cases Subsingleton.elim leftDecision rightDecision
  exact @ExecutionState.coordinate_reindex_mapClassical A B _ _ leftDecision R S state basis update

private lemma reference_select {C D : Type} [Fintype C] [DecidableEq D]
    {R S : Register} (state : ExecutionState C R) (basis : R.Index ≃ S.Index)
    (read : C → D) (selected : D) :
    (state.reindex (S := S) basis).selectClassical read selected =
      (state.selectClassical read selected).reindex (S := S) basis := by
  apply ExecutionState.ext
  intro value
  apply DensityOperator.ext
  ext row column
  simp only [selectClassical_block, reindex_block_entry,
    apply_ite DensityOperator.matrix]
  split <;> rfl

private lemma reference_kernel {C Outcome : Type} [Fintype C] [Fintype Outcome]
    {R S : Register} (state : ExecutionState C R) (basis : R.Index ≃ S.Index)
    (transition : C → PMF Outcome) :
    kernelChoice (state.reindex (S := S) basis) transition =
      (kernelChoice state transition).reindex (S := S) basis := by
  apply ExecutionState.ext
  rintro ⟨value, outcome⟩
  apply DensityOperator.ext
  ext row column
  simp only [kernelChoice_block_matrix, reindex_block_entry, Matrix.smul_apply]

private lemma reference_unitary {C : Type} [Fintype C] {R Reference Other : Register}
    (state : ExecutionState C (R.prod Reference))
    (basis : Reference.Index ≃ Other.Index) (program : C → UnitaryOperator R) :
    (state.reindex (S := R.prod Other) ((Equiv.refl R.Index).prodCongr basis)).applyUnitary
        (fun value => UnitaryOperator.prodTensor (program value) (1 : UnitaryOperator Other)) =
      (state.applyUnitary (fun value =>
        UnitaryOperator.prodTensor (program value) (1 : UnitaryOperator Reference))).reindex
          (S := R.prod Other)
          ((Equiv.refl R.Index).prodCongr basis) := by
  apply ExecutionState.ext
  intro value
  apply DensityOperator.ext
  ext row column
  change (DensityOperator.applyUnitary
    (UnitaryOperator.prodTensor (program value) (1 : UnitaryOperator Other))
      ((state.reindex (S := R.prod Other)
        ((Equiv.refl R.Index).prodCongr basis)).block value)).matrix
        (row.1, row.2) (column.1, column.2) =
    (DensityOperator.applyUnitary
      (UnitaryOperator.prodTensor (program value) (1 : UnitaryOperator Reference))
        (state.block value)).matrix (row.1, basis.symm row.2) (column.1, basis.symm column.2)
  rw [DensityOperator.localUnitary_block, DensityOperator.localUnitary_block]
  rfl

private lemma reference_measure {C O : Type} [Fintype C] [Fintype O] [DecidableEq O]
    {R S : Register} (state : ExecutionState C R) (basis : R.Index ≃ S.Index)
    (original : R.Index → O) (transported : S.Index → O)
    (reads : ∀ value, original (basis.symm value) = transported value) :
    (state.reindex (S := S) basis).measureZ transported =
      (state.measureZ original).reindex (S := S) basis := by
  apply ExecutionState.ext
  intro value
  apply DensityOperator.ext
  ext row column
  change (ZMeasurement.branch transported value.2
      ((state.reindex (S := S) basis).block value.1)).matrix row column =
    (ZMeasurement.branch original value.2 (state.block value.1)).matrix
      (basis.symm row) (basis.symm column)
  simp only [ZMeasurement.branch_matrix, reads, reindex_block_entry]

end ExecutionState

namespace Execution

private lemma reference_prepare {C : Type} [Fintype C]
    {ctx : RuntimeCtx .quantum} {Reference Other : Register} {count : Nat}
    (state : ExecutionState C (ctx.register.prod Reference))
    (basis : Reference.Index ≃ Other.Index) (key : StorageKey)
    (layout : QuantumLayout count) (fresh : key ∉ ctx.keys)
    (disjoint : List.Disjoint layout.identities ctx.physicalIdx)
    (prepared : NormalizedVector layout.register) :
    prepareContext (state.reindex (S := ctx.register.prod Other)
        ((Equiv.refl ctx.register.Index).prodCongr basis))
        key layout fresh disjoint prepared =
      (prepareContext state key layout fresh disjoint prepared).reindex
        (S := (ctx.addOwnedLayout key layout fresh disjoint).register.prod Other)
        ((Equiv.refl (ctx.addOwnedLayout key layout fresh disjoint).register.Index).prodCongr
          basis) := by
  apply ExecutionState.ext
  intro value
  apply DensityOperator.ext
  ext row column
  obtain ⟨⟨newRow, oldRow⟩, rowEquation⟩ :=
    (preparedLocalBasisEquiv ctx key layout fresh disjoint).surjective row.1
  obtain ⟨⟨newColumn, oldColumn⟩, columnEquation⟩ :=
    (preparedLocalBasisEquiv ctx key layout fresh disjoint).surjective column.1
  have leftEntry := prepareContext_joined_entry
    (state.reindex (S := ctx.register.prod Other) ((Equiv.refl ctx.register.Index).prodCongr basis))
    key layout fresh disjoint prepared value newRow newColumn
    (oldRow, row.2) (oldColumn, column.2)
  have rightEntry := prepareContext_joined_entry state key layout fresh disjoint prepared
    value newRow newColumn (oldRow, basis.symm row.2) (oldColumn, basis.symm column.2)
  simp only [prepareContextBasisEquiv_pair, rowEquation, columnEquation,
    ExecutionState.reindex_block_entry] at leftEntry rightEntry ⊢
  exact leftEntry.trans rightEntry.symm

namespace State

private lemma reference_history {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference Other : Register} {H K : Type} [Fintype H] [Fintype K]
    (state : State ctx Reference H) (basis : Reference.Index ≃ Other.Index) (update : H → K) :
    State.mapHistory (ctx := ctx) (Reference := Other)
        (state.reindex (S := ctx.register.prod Other)
          ((Equiv.refl ctx.register.Index).prodCongr basis)) update =
      (state.mapHistory update).reindex (S := ctx.register.prod Other)
        ((Equiv.refl ctx.register.Index).prodCongr basis) :=
  ExecutionState.coordinate_reindex_mapClassical state _ _

private lemma reference_pushWorkspace {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference Other : Register} {H : Type} [Fintype H]
    (state : State ctx Reference H) (basis : Reference.Index ≃ Other.Index)
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys) :
    State.pushWorkspace
        (state.reindex (S := ctx.register.prod Other)
          ((Equiv.refl ctx.register.Index).prodCongr basis)) key shape fresh =
      (state.pushWorkspace key shape fresh).reindex
        (S := (ctx.addWorkspace key shape fresh).register.prod Other)
        ((Equiv.refl (ctx.addWorkspace key shape fresh).register.Index).prodCongr basis) := by
  unfold pushWorkspace
  exact ExecutionState.reference_map (R := ctx.register.prod Reference)
    (S := ctx.register.prod Other) _ _ state
    ((Equiv.refl ctx.register.Index).prodCongr basis) _

private lemma reference_popWorkspace {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference Other : Register} {H : Type} [Fintype H]
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    (state : State (ctx.addWorkspace key shape fresh) Reference H)
    (basis : Reference.Index ≃ Other.Index) :
    State.popWorkspace key shape fresh
        (state.reindex (S := (ctx.addWorkspace key shape fresh).register.prod Other)
          ((Equiv.refl (ctx.addWorkspace key shape fresh).register.Index).prodCongr basis)) =
      (State.popWorkspace key shape fresh state).reindex
        (S := ctx.register.prod Other)
        ((Equiv.refl ctx.register.Index).prodCongr basis) := by
  unfold popWorkspace
  exact ExecutionState.reference_map (R := ctx.register.prod Reference)
    (S := ctx.register.prod Other) _ _ state
    ((Equiv.refl ctx.register.Index).prodCongr basis) _

end State

/-- The actual Boolean partition and selected child history commute with Reference reindexing. -/
lemma conditionalPreserving_reference {kind : ProblemKind} {pre post : RuntimeCtx kind}
    {Hidden LeftPath RightPath : Type} [Fintype Hidden] [Fintype LeftPath] [Fintype RightPath]
    (read : Store pre → Bool)
    (first : (Reference : Register) → Preserving Hidden pre post Reference LeftPath)
    (second : (Reference : Register) → Preserving Hidden pre post Reference RightPath)
    {Reference Other : Register} (basis : Reference.Index ≃ Other.Index)
    (firstNatural : ∀ {H : Type} [Fintype H]
      (state : State pre Reference (Hidden × H)),
      (first Other (state.reindex (S := pre.register.prod Other)
        ((Equiv.refl pre.register.Index).prodCongr basis))).val =
        (first Reference state).val.reindex (S := post.register.prod Other)
          ((Equiv.refl post.register.Index).prodCongr basis))
    (secondNatural : ∀ {H : Type} [Fintype H]
      (state : State pre Reference (Hidden × H)),
      (second Other (state.reindex (S := pre.register.prod Other)
        ((Equiv.refl pre.register.Index).prodCongr basis))).val =
        (second Reference state).val.reindex (S := post.register.prod Other)
          ((Equiv.refl post.register.Index).prodCongr basis))
    {H : Type} [Fintype H] (state : State pre Reference (Hidden × H)) :
    (conditionalPreserving read (first Other) (second Other)
      (state.reindex (S := pre.register.prod Other)
        ((Equiv.refl pre.register.Index).prodCongr basis))).val =
      (conditionalPreserving read (first Reference) (second Reference) state).val.reindex
        (S := post.register.prod Other) ((Equiv.refl post.register.Index).prodCongr basis) := by
  let run (Reference : Register) (choice : Bool)
      (part : State pre Reference (Hidden × H)) :
      State post Reference (Hidden × (H × (LeftPath ⊕ RightPath))) :=
    match choice with
    | true => (first Reference part).val.mapHistory
        (fun history => (history.1, (history.2.1, Sum.inl history.2.2)))
    | false => (second Reference part).val.mapHistory
        (fun history => (history.1, (history.2.1, Sum.inr history.2.2)))
  have runNatural (choice : Bool) (part : State pre Reference (Hidden × H)) :
      run Other choice (part.reindex (S := pre.register.prod Other)
        ((Equiv.refl pre.register.Index).prodCongr basis)) =
        (run Reference choice part).reindex (S := post.register.prod Other)
          ((Equiv.refl post.register.Index).prodCongr basis) := by
    cases choice with
    | false =>
        dsimp only [run]
        rw [secondNatural, State.reference_history]
    | true =>
        dsimp only [run]
        rw [firstNatural, State.reference_history]
  have block (Reference : Register) (part : State pre Reference (Hidden × H))
      (label : Store post × (Hidden × (H × (LeftPath ⊕ RightPath)))) :
      ((conditionalPreserving read (first Reference) (second Reference) part).val.block
        label).matrix =
        ∑ choice : Bool,
          ((run Reference choice
            (part.selectClassical (fun record => read record.1) choice)).block label).matrix := rfl
  apply ExecutionState.ext
  intro label
  apply DensityOperator.ext
  ext row column
  rw [block, ExecutionState.reindex_block_entry, block]
  simp only [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro choice _
  rw [ExecutionState.reference_select, runNatural]
  rfl

end Execution

namespace Circuit

private lemma reference_iterate {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {allowAllocation : Bool}
    (environment : model.Environment)
    (body : Circuit model ctx ctx allowAllocation) {Reference Other : Register}
    (basis : Reference.Index ≃ Other.Index)
    (natural : ∀ {H : Type} [Fintype H] (state : State ctx Reference (model.HiddenState × H)),
      body.execute environment Other (state.reindex (S := ctx.register.prod Other)
        ((Equiv.refl ctx.register.Index).prodCongr basis)) =
        (body.execute environment Reference state).reindex
        (S := ctx.register.prod Other)
          ((Equiv.refl ctx.register.Index).prodCongr basis))
    (count : Nat) {H : Type} [Fintype H] (state : State ctx Reference (model.HiddenState × H)) :
    (Circuit.iterate count body).execute environment Other
        (state.reindex (S := ctx.register.prod Other)
        ((Equiv.refl ctx.register.Index).prodCongr basis)) =
      ((Circuit.iterate count body).execute environment Reference state).reindex
        (S := ctx.register.prod Other)
        ((Equiv.refl ctx.register.Index).prodCongr basis) := by
  induction count generalizing H with
  | zero => rw [execute_iterate_zero, execute_iterate_zero, State.reference_history]
  | succ count induction =>
      rw [execute_iterate_succ, natural, induction,
        State.reference_history, execute_iterate_succ]

/-- Actual execution commutes with an arbitrary change of external-reference basis. -/
lemma execute_referenceReindex {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    {allowAllocation : Bool}
    (code : Circuit model pre post allowAllocation) (environment : model.Environment)
    {Reference Other : Register}
    (basis : Reference.Index ≃ Other.Index) {H : Type} [Fintype H]
    (state : State pre Reference (model.HiddenState × H)) :
    code.execute environment Other (state.reindex (S := pre.register.prod Other)
        ((Equiv.refl pre.register.Index).prodCongr basis)) =
      (code.execute environment Reference state).reindex
        (S := post.register.prod Other)
        ((Equiv.refl post.register.Index).prodCongr basis) := by
  induction code generalizing Reference Other H with
  | id ctx =>
      rw [execute_id, execute_id]
      exact ExecutionState.reference_map _ _ _ _ _
  | classical application =>
      rw [execute_classical, execute_classical, ExecutionState.reference_kernel]
      exact ExecutionState.reference_map _ _ _ _ _
  | classicalQuery application =>
      dsimp only [execute, interpret, queryStep]
      rw [ExecutionState.reference_kernel]
      exact ExecutionState.reference_map _ _ _ _ _
  | unitary program =>
      rw [execute_unitary, execute_unitary, ExecutionState.reference_unitary]
      exact ExecutionState.reference_map _ _ _ _ _
  | operandGate application =>
      dsimp only [execute, interpret, GateModel.Operands.execute]
      rw [ExecutionState.reference_unitary]
      exact ExecutionState.reference_map _ _ _ _ _
  | wordQuery application =>
      dsimp only [execute, interpret, OracleModel.WordQuery.execute]
      rw [ExecutionState.reference_unitary]
      exact ExecutionState.reference_map _ _ _ _ _
  | @measureZ gates oracles ctx operations services allowAllocation wire output =>
      rw [execute_measureZ, execute_measureZ]
      erw [ExecutionState.reference_measure (S := ctx.register.prod Other) state
        ((Equiv.refl ctx.register.Index).prodCongr basis) (fun value => value.1 wire)
        (fun value : (ctx.register.prod Other).Index => value.1 wire) (fun _ => rfl)]
      exact ExecutionState.reference_map _ _ _ _ _
  | retain ctx key shape fresh =>
      rw [execute_retain, execute_retain]
      exact ExecutionState.reference_map _ _ _ _ _
  | prepareZero ctx key layout fresh disjoint =>
      rw [execute_prepareZero, execute_prepareZero]
      dsimp only [State.prepare, State.mapHistory]
      rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance),
        ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
      rw [Execution.reference_prepare]
      exact ExecutionState.reference_map _ _ _ _ _
  | seq first second firstEquation secondEquation =>
      rw [execute_seq, firstEquation, secondEquation, State.reference_history, execute_seq]
  | ifBit input whenTrue whenFalse trueEquation falseEquation =>
      exact conditionalPreserving_reference (fun store => (store.read input).toBool)
        (fun Reference {_} _ original => interpret whenTrue environment Reference original)
        (fun Reference {_} _ original => interpret whenFalse environment Reference original)
        basis (fun {_} _ original => trueEquation environment basis original)
        (fun {_} _ original => falseEquation environment basis original) state
  | ifOutcome input target whenEqual whenOther equalEquation otherEquation =>
      exact conditionalPreserving_reference
        (fun store => decide ((store.read input).toFin = target))
        (fun Reference {_} _ original => interpret whenEqual environment Reference original)
        (fun Reference {_} _ original => interpret whenOther environment Reference original)
        basis (fun {_} _ original => equalEquation environment basis original)
        (fun {_} _ original => otherEquation environment basis original) state
  | iterate count body bodyEquation =>
      exact reference_iterate environment body basis
        (fun {_} _ original => bodyEquation environment basis original) count state
  | workspace ctx key shape fresh body bodyEquation =>
      change State.popWorkspace key shape fresh
          (body.execute environment Other (State.pushWorkspace
            (state.reindex (S := ctx.register.prod Other)
              ((Equiv.refl ctx.register.Index).prodCongr basis)) key shape fresh)) =
        (State.popWorkspace key shape fresh
          (body.execute environment Reference (state.pushWorkspace key shape fresh))).reindex
            (S := ctx.register.prod Other) ((Equiv.refl ctx.register.Index).prodCongr basis)
      rw [State.reference_pushWorkspace, bodyEquation, State.reference_popWorkspace]
  | embed placement body bodyEquation =>
      exact embedPreserving_reference placement (fun Reference {_} _ original =>
        interpret body environment Reference original)
        (fun {_ _} basis {_} _ original => bodyEquation environment basis original) basis state
  | @quantumLayoutView gates oracles operations services original viewed allocation
      view body bodyEquation =>
      change view.join (body.execute environment Other (view.split
        (state.reindex (S := original.register.prod Other)
          ((Equiv.refl original.register.Index).prodCongr basis)))) = _
      rw [view.split_reference, bodyEquation, view.join_reference]
      rfl
  | parallelClassical join separate first second firstEquation secondEquation =>
      exact parallelPreserving_reference join separate
        (fun Reference {_} _ original => interpret first
          ⟨environment.quantum, join.interpretationLeft environment.classical⟩ Reference original)
        (fun Reference {_} _ original => interpret second
          ⟨environment.quantum, join.interpretationRight environment.classical⟩ Reference original)
        (fun {_ _} basis {_} _ original => firstEquation
          ⟨environment.quantum, join.interpretationLeft environment.classical⟩ basis original)
        (fun {_ _} basis {_} _ original => secondEquation
          ⟨environment.quantum, join.interpretationRight environment.classical⟩ basis original)
        basis state
  | parallelQuantum join separate first second firstEquation secondEquation =>
      exact parallelPreserving_reference join separate
        (fun Reference {_} _ original => interpret first
          ⟨environment.quantum, join.interpretationLeft environment.classical⟩ Reference original)
        (fun Reference {_} _ original => interpret second
          ⟨environment.quantum, join.interpretationRight environment.classical⟩ Reference original)
        (fun {_ _} basis {_} _ original => firstEquation
          ⟨environment.quantum, join.interpretationLeft environment.classical⟩ basis original)
        (fun {_ _} basis {_} _ original => secondEquation
          ⟨environment.quantum, join.interpretationRight environment.classical⟩ basis original)
        basis state

end Circuit
end
end QuantumAlg
