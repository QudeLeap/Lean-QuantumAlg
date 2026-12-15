/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Control

import all QuantumAlg.Core.Execution.Owned.CircuitRestoration
import all QuantumAlg.Core.Execution.Borrowed.Parallel
import all QuantumAlg.Core.Execution.Borrowed.LayoutView
import all QuantumAlg.Core.Execution.Context.Layout.View.Borrowed

/-!
# Complete borrowed restoration for actual circuits on owned quantum systems

Classical dispatch is the actual finite sum of the selected input fibers.
Restoration in each selected fiber therefore restores the entire original
borrowed classical-quantum-reference state. This composes the actual syntax,
including preparation, finite iteration and lexical workspace. Local quantum
steps require only that the input layout contains no borrowed quantum wires;
all borrowed classical correlations with the external reference remain intact.
-/

namespace QuantumAlg.Circuit

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private lemma transported_history {kind : ProblemKind} {pre post : RuntimeCtx kind}
    (Reference : Register) (sameShape : post.borrowedClassicalShape = pre.borrowedClassicalShape)
    (sameRegister : post.borrowedQuantumLayout.register = pre.borrowedQuantumLayout.register)
    {History Next : Type} [Fintype History] [Fintype Next]
    (state : State post Reference History) (update : History → Next) :
    transportBorrowed Reference sameShape sameRegister
        (observeBorrowed Reference (state.mapHistory update)) =
      transportBorrowed Reference sameShape sameRegister (observeBorrowed Reference state) :=
  congrArg (transportBorrowed Reference sameShape sameRegister)
    (observeBorrowed_mapHistory state update)

/-- One selected child result, retaining its complete path in the actual sum arm. -/
private def restorationConditionalPart {kind : ProblemKind} {pre post : RuntimeCtx kind}
    {Hidden LeftPath RightPath : Type}
    [Fintype Hidden] [Fintype LeftPath] [Fintype RightPath]
    {Reference : Register}
    (first : Preserving Hidden pre post Reference LeftPath)
    (second : Preserving Hidden pre post Reference RightPath)
    {H : Type} [Fintype H] (choice : Bool) (part : State pre Reference (Hidden × H)) :
    State post Reference (Hidden × (H × (LeftPath ⊕ RightPath))) :=
  match choice with
  | true => (first part).val.mapHistory
      (fun history => (history.1, (history.2.1, Sum.inl history.2.2)))
  | false => (second part).val.mapHistory
      (fun history => (history.1, (history.2.1, Sum.inr history.2.2)))

private lemma restorationConditionalPart_mass {kind : ProblemKind}
    {pre post : RuntimeCtx kind} {Hidden LeftPath RightPath : Type}
    [Fintype Hidden] [Fintype LeftPath] [Fintype RightPath]
    {Reference : Register}
    (first : Preserving Hidden pre post Reference LeftPath)
    (second : Preserving Hidden pre post Reference RightPath)
    {H : Type} [Fintype H] (choice : Bool) (part : State pre Reference (Hidden × H)) :
    (restorationConditionalPart first second choice part).mass = part.mass := by
  cases choice with
  | false =>
      exact (State.mapHistory_mass (second part).val
        (fun (history : Hidden × (H × RightPath)) =>
          (history.1, (history.2.1, (Sum.inr history.2.2 : LeftPath ⊕ RightPath))))).trans
        (second part).property
  | true =>
      exact (State.mapHistory_mass (first part).val
        (fun (history : Hidden × (H × LeftPath)) =>
          (history.1, (history.2.1, (Sum.inl history.2.2 : LeftPath ⊕ RightPath))))).trans
        (first part).property

/-- An opaque state equality exposes only the actual conditional's finite sum of child blocks. -/
private lemma conditionalPreserving_restoration_sum {kind : ProblemKind}
    {pre post : RuntimeCtx kind} {Hidden LeftPath RightPath : Type}
    [Fintype Hidden] [Fintype LeftPath] [Fintype RightPath]
    {Reference : Register} (read : Store pre → Bool)
    (first : Preserving Hidden pre post Reference LeftPath)
    (second : Preserving Hidden pre post Reference RightPath)
    {H : Type} [Fintype H] (state : State pre Reference (Hidden × H))
    (total : ∑ choice : Bool,
      (restorationConditionalPart first second choice
        (state.selectClassical (fun entry => read entry.1) choice)).mass ≤ 1) :
    (conditionalPreserving read first second state).val =
      ExecutionState.finiteSum
        (fun choice : Bool => restorationConditionalPart first second choice
          (state.selectClassical (fun entry => read entry.1) choice)) total := by
  apply ExecutionState.ext
  intro label
  apply DensityOperator.ext
  rfl

/-- Two fixed bodies restore the complete borrowed state of their Boolean input partition. -/
private lemma borrowedRestored_conditional {model : ExecutionModel}
    {pre post : RuntimeCtx model.kind} {allowAllocation : Bool}
    (read : Store pre → Bool) (first second : Circuit model pre post allowAllocation)
    (environment : model.Environment) (Reference : Register)
    (firstRestores : ∀ {History : Type} [Fintype History]
      (state : State pre Reference (model.HiddenState × History)),
      first.BorrowedRestored Reference state (first.execute environment Reference state))
    (secondRestores : ∀ {History : Type} [Fintype History]
      (state : State pre Reference (model.HiddenState × History)),
      second.BorrowedRestored Reference state (second.execute environment Reference state))
    {History : Type} [Fintype History]
    (state : State pre Reference (model.HiddenState × History)) :
    first.BorrowedRestored Reference state
      (conditionalPreserving read (interpret first environment Reference)
        (interpret second environment Reference) state).val := by
  let selected := state.selectClassical (fun entry => read entry.1)
  let family : Bool → State post Reference
      (model.HiddenState × (History × (first.Path ⊕ second.Path))) := fun choice =>
    restorationConditionalPart (interpret first environment Reference)
      (interpret second environment Reference) choice (selected choice)
  have familyMass (choice : Bool) : (family choice).mass = (selected choice).mass :=
    restorationConditionalPart_mass (interpret first environment Reference)
      (interpret second environment Reference) choice (selected choice)
  have total : ∑ choice, (family choice).mass ≤ 1 := by
    simp only [familyMass]
    exact state.sum_selectClassical_mass_le_one (fun entry => read entry.1)
  have actual : (conditionalPreserving read (interpret first environment Reference)
        (interpret second environment Reference) state).val =
      ExecutionState.finiteSum family total :=
    conditionalPreserving_restoration_sum read (interpret first environment Reference)
      (interpret second environment Reference) state total
  have selectedTotal : ∑ choice, (selected choice).mass ≤ 1 :=
    state.sum_selectClassical_mass_le_one (fun entry => read entry.1)
  have each (choice : Bool) :
      transportBorrowed Reference first.borrowedClassicalShape_preserved
          first.borrowedRegister_preserved (observeBorrowed Reference (family choice)) =
        observeBorrowed Reference (selected choice) := by
    cases choice with
    | false =>
        have mapped := transported_history Reference first.borrowedClassicalShape_preserved
          first.borrowedRegister_preserved
          (second.execute environment Reference (selected false))
          (fun history => (history.1, (history.2.1,
            (Sum.inr history.2.2 : first.Path ⊕ second.Path))))
        exact mapped.trans (secondRestores (selected false))
    | true =>
        have mapped := transported_history Reference first.borrowedClassicalShape_preserved
          first.borrowedRegister_preserved
          (first.execute environment Reference (selected true))
          (fun history => (history.1, (history.2.1,
            (Sum.inl history.2.2 : first.Path ⊕ second.Path))))
        exact mapped.trans (firstRestores (selected true))
  rw [BorrowedRestored, observeBorrowedAfter, actual, observeBorrowed_finiteSum,
    transportBorrowed_finiteSum]
  calc
    _ = ExecutionState.finiteSum (fun choice => observeBorrowed Reference (selected choice))
        (by simpa only [observeBorrowed_mass] using selectedTotal) := by
      apply ExecutionState.ext
      intro value
      apply DensityOperator.ext
      simp only [ExecutionState.finiteSum_block_matrix, each]
    _ = observeBorrowed Reference (ExecutionState.finiteSum selected selectedTotal) :=
      (observeBorrowed_finiteSum selected selectedTotal).symm
    _ = observeBorrowed Reference state :=
      congrArg (observeBorrowed Reference)
        (ExecutionState.finiteSum_selectClassical state (fun entry => read entry.1))

/-- A stored bit preserves the complete borrowed state when each fixed arm does. -/
lemma borrowedRestored_ifBit {model : ExecutionModel}
    {pre post : RuntimeCtx model.kind} {allowAllocation : Bool} (input : CInputRef pre .bit)
    (first second : Circuit model pre post allowAllocation)
    (environment : model.Environment) (Reference : Register)
    (firstRestores : ∀ {History : Type} [Fintype History]
      (state : State pre Reference (model.HiddenState × History)),
      first.BorrowedRestored Reference state (first.execute environment Reference state))
    (secondRestores : ∀ {History : Type} [Fintype History]
      (state : State pre Reference (model.HiddenState × History)),
      second.BorrowedRestored Reference state (second.execute environment Reference state))
    {History : Type} [Fintype History]
    (state : State pre Reference (model.HiddenState × History)) :
    (Circuit.ifBit input first second).BorrowedRestored Reference state
      ((Circuit.ifBit input first second).execute environment Reference state) :=
  borrowedRestored_conditional (fun store => (store.read input).toBool)
    first second environment Reference firstRestores secondRestores state

private lemma embedding_noBorrowedQuantum {kind : ProblemKind}
    {localCtx caller : RuntimeCtx kind} (placement : ContextEmbedding localCtx caller)
    (noBorrowedQuantum : caller.borrowedQuantumWires = []) :
    localCtx.borrowedQuantumWires = [] := by
  have permuted := placement.contextEmbedding_borrowedQuantumWires_perm
  rw [noBorrowedQuantum] at permuted
  exact List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp permuted.eq_nil).1

/-- Actual owned-system execution restores all borrowed classical-reference correlations. -/
lemma borrowedRestored_of_noBorrowedQuantum {model : ExecutionModel}
    {pre post : RuntimeCtx model.kind} {allowAllocation : Bool}
    (code : Circuit model pre post allowAllocation) (environment : model.Environment) :
    ∀ (_noBorrowedQuantum : pre.borrowedQuantumWires = []) (Reference : Register)
      {History : Type} [Fintype History]
      (state : State pre Reference (model.HiddenState × History)),
      code.BorrowedRestored Reference state (code.execute environment Reference state) := by
  induction code with
  | id ctx =>
      intro _ Reference History _ state
      exact borrowedRestored_id (environment := environment) (ctx := ctx)
        (Reference := Reference) (H := History) state
  | classical op =>
      intro _ Reference History _ state
      exact borrowedRestored_classical (environment := environment) op state
  | classicalQuery application =>
      intro _ Reference History _ state
      exact borrowedRestored_classicalQuery (environment := environment) application state
  | unitary program =>
      intro noBorrowedQuantum Reference History _ state
      exact borrowedRestored_unitary_classicalReference
        (environment := environment) noBorrowedQuantum program state
  | operandGate application =>
      intro noBorrowedQuantum Reference History _ state
      exact borrowedRestored_operandGate_classicalReference
        (environment := environment) noBorrowedQuantum application state
  | wordQuery application =>
      intro noBorrowedQuantum Reference History _ state
      exact borrowedRestored_wordQuery_classicalReference
        (environment := environment) noBorrowedQuantum application state
  | measureZ wire output =>
      intro noBorrowedQuantum Reference History _ state
      exact borrowedRestored_measureZ_classicalReference
        (environment := environment) noBorrowedQuantum ⟨wire, output⟩ state
  | retain ctx key shape fresh =>
      intro _ Reference History _ state
      exact borrowedRestored_retain (environment := environment) key shape fresh state
  | prepareZero ctx key layout fresh disjoint =>
      intro _ Reference History _ state
      exact borrowedRestored_prepareZero
        (environment := environment) state key layout fresh disjoint
  | seq first second firstIH secondIH =>
      intro noBorrowedQuantum Reference History _ state
      exact borrowedRestored_seq (environment := environment) first second state
        (firstIH environment noBorrowedQuantum Reference state)
        (secondIH environment (first.borrowedQuantumWires_preserved.trans
          noBorrowedQuantum) Reference _)
  | ifBit input first second firstIH secondIH =>
      intro noBorrowedQuantum Reference History _ state
      exact borrowedRestored_conditional (fun store => (store.read input).toBool)
        first second environment Reference
        (fun {_} _ initial => firstIH environment noBorrowedQuantum Reference initial)
        (fun {_} _ initial => secondIH environment noBorrowedQuantum Reference initial) state
  | ifOutcome input target first second firstIH secondIH =>
      intro noBorrowedQuantum Reference History _ state
      exact borrowedRestored_conditional
        (fun store => decide ((store.read input).toFin = target)) first second environment Reference
        (fun {_} _ initial => firstIH environment noBorrowedQuantum Reference initial)
        (fun {_} _ initial => secondIH environment noBorrowedQuantum Reference initial) state
  | iterate count body bodyIH =>
      intro noBorrowedQuantum Reference History _ state
      exact borrowedRestored_iterate (environment := environment) body Reference
        (fun {_} _ initial => bodyIH environment noBorrowedQuantum Reference initial) count state
  | workspace ctx key shape fresh body bodyIH =>
      intro noBorrowedQuantum Reference History _ state
      exact borrowedRestored_workspace (environment := environment) key shape fresh body Reference
        (fun {_} _ initial => bodyIH environment
          ((ctx.borrowedQuantumWires_addWorkspace key shape fresh).trans noBorrowedQuantum)
          Reference initial) state
  | embed placement body bodyIH =>
      intro noBorrowedQuantum Reference History _ state
      exact borrowedRestored_embed (environment := environment) placement body
        (fun ref {_} _ initial => bodyIH environment
          (embedding_noBorrowedQuantum placement noBorrowedQuantum) ref initial)
        Reference state
  | quantumLayoutView view body bodyIH =>
      intro noBorrowedQuantum Reference History _ state
      exact borrowedRestored_quantumLayoutView view body environment Reference state
        (bodyIH environment (view.borrowedQuantumWires_eq.symm.trans noBorrowedQuantum)
          Reference (view.split state))
  | parallelClassical join separate first second firstIH secondIH =>
      intro noBorrowedQuantum Reference History _ state
      exact borrowedRestored_parallelClassical
        (environment := environment) join separate first second
        (fun ref {_} _ initial => firstIH
          ⟨environment.quantum, join.interpretationLeft environment.classical⟩
          (embedding_noBorrowedQuantum
            (ContextEmbedding.alongUnion _ _ separate) noBorrowedQuantum) ref initial)
        (fun ref {_} _ initial => secondIH
          ⟨environment.quantum, join.interpretationRight environment.classical⟩
          (embedding_noBorrowedQuantum
            (ContextEmbedding.alongUnionRight _ _ separate) noBorrowedQuantum) ref initial)
        Reference state
  | parallelQuantum join separate first second firstIH secondIH =>
      intro noBorrowedQuantum Reference History _ state
      exact borrowedRestored_parallelQuantum (environment := environment) join separate first second
        (fun ref {_} _ initial => firstIH
          ⟨environment.quantum, join.interpretationLeft environment.classical⟩
          (embedding_noBorrowedQuantum
            (ContextEmbedding.alongUnion _ _ separate) noBorrowedQuantum) ref initial)
        (fun ref {_} _ initial => secondIH
          ⟨environment.quantum, join.interpretationRight environment.classical⟩
          (embedding_noBorrowedQuantum
            (ContextEmbedding.alongUnionRight _ _ separate) noBorrowedQuantum) ref initial)
        Reference state

end

end QuantumAlg.Circuit
