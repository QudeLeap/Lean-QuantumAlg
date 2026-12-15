/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.Allocation.Intermediate
import all QuantumAlg.Core.Execution.Quantum.Query.Word.Reference
import all QuantumAlg.Core.Execution.Quantum.Gate.Operands.Execution
import all QuantumAlg.Core.Execution.Context.Layout.View.Laws

import all QuantumAlg.Core.Execution.Composition.Reference.Preservation
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.Classical.Iteration
import all QuantumAlg.Core.Execution.Control

/-!
# No signalling to the complete external reference

Circuits returning to their initial context preserve the reference density operator
when all actual outcomes are summed. The proof follows the existing closed
interpreter, including actual service transitions, physical embeddings and
parallel composition and lexical workspaces. It permits arbitrary entanglement and
correlations with classical storage without conditioning on a successful path
[dW19, qcnotes.tex:5381,5405,5409,6827].
-/

namespace QuantumAlg.Execution

noncomputable section

attribute [local instance] Classical.decEq

/-- Summing both actual store fibers preserves the entire external Reference marginal. -/
lemma conditionalPreserving_referenceMarginal {kind : ProblemKind}
    {pre post : RuntimeCtx kind} {Reference : Register}
    {Hidden LeftPath RightPath : Type} [Fintype Hidden] [Fintype LeftPath] [Fintype RightPath]
    (read : Store pre → Bool)
    (first : Preserving Hidden pre post Reference LeftPath)
    (second : Preserving Hidden pre post Reference RightPath)
    (firstPreserves : ReferencePreserving first) (secondPreserves : ReferencePreserving second) :
    ReferencePreserving (conditionalPreserving read first second) := by
  intro H _ state
  let run (choice : Bool) (part : State pre Reference (Hidden × H)) :
      State post Reference (Hidden × (H × (LeftPath ⊕ RightPath))) :=
    match choice with
    | true => (first part).val.mapHistory
        (fun history => (history.1, (history.2.1, Sum.inl history.2.2)))
    | false => (second part).val.mapHistory
        (fun history => (history.1, (history.2.1, Sum.inr history.2.2)))
  have runMass (choice : Bool) (part : State pre Reference (Hidden × H)) :
      (run choice part).mass = part.mass := by
    cases choice with
    | false => exact (State.mapHistory_mass _ _).trans (second part).property
    | true => exact (State.mapHistory_mass _ _).trans (first part).property
  let family (choice : Bool) :=
    run choice (state.selectClassical (fun record => read record.1) choice)
  have bounded : ∑ choice, (family choice).mass ≤ 1 := by
    simp only [family, runMass]
    exact state.sum_selectClassical_mass_le_one (fun record => read record.1)
  have actual : (conditionalPreserving read first second state).val =
      ExecutionState.finiteSum family bounded := rfl
  have familyPreserves (choice : Bool) :
      (family choice).referenceMarginal =
        (state.selectClassical (fun record => read record.1) choice).referenceMarginal := by
    cases choice with
    | false =>
        dsimp only [family, run]
        rw [State.mapHistory_referenceMarginal, secondPreserves]
    | true =>
        dsimp only [family, run]
        rw [State.mapHistory_referenceMarginal, firstPreserves]
  apply DensityOperator.ext
  ext row column
  rw [actual, ExecutionState.referenceMarginal_finiteSum_entry]
  simp only [familyPreserves]
  have complete := ExecutionState.sum_referenceMarginal_selectClassical state
    (fun record => read record.1) row column
  have sameDecision : Classical.decEq Bool = instDecidableEqBool := Subsingleton.elim _ _
  rw [sameDecision] at complete
  exact complete

end

end QuantumAlg.Execution

namespace QuantumAlg.Circuit

noncomputable section

open Execution

attribute [local instance] Classical.decEq

private lemma referenceMarginal_map_decisions
    {C D : Type} [Fintype C] [Fintype D] {R Reference : Register}
    {decision : DecidableEq D} (state : ExecutionState C (R.prod Reference))
    (read : C → D) :
    (@ExecutionState.mapClassical C D _ _ _ decision state read).referenceMarginal =
      state.referenceMarginal :=
  @ExecutionState.mapClassical_referenceMarginal C D _ _ decision R Reference state read

private lemma iterate_referenceMarginal {model : ExecutionModel}
    {ctx : RuntimeCtx model.kind} {allowAllocation : Bool}
    (body : Circuit model ctx ctx allowAllocation) (environment : model.Environment)
    (Reference : Register)
    (preserves : ∀ {H : Type} [Fintype H]
      (state : State ctx Reference (model.HiddenState × H)),
      (body.execute environment Reference state).referenceMarginal = state.referenceMarginal)
    (count : Nat) {H : Type} [Fintype H]
    (state : State ctx Reference (model.HiddenState × H)) :
    ((Circuit.iterate count body).execute environment Reference state).referenceMarginal =
      state.referenceMarginal := by
  induction count generalizing H with
  | zero =>
      rw [execute_iterate_zero, State.mapHistory_referenceMarginal]
  | succ count ih =>
      rw [execute_iterate_succ, State.mapHistory_referenceMarginal, ih, preserves]

private lemma execute_referenceMarginal_of_same_context {model : ExecutionModel}
    {pre post : RuntimeCtx model.kind} {allowAllocation : Bool}
    (code : Circuit model pre post allowAllocation) (environment : model.Environment)
    (fixed : pre = post)
    {Reference : Register} {H : Type} [Fintype H]
    (state : State pre Reference (model.HiddenState × H)) :
    (code.execute environment Reference state).referenceMarginal = state.referenceMarginal := by
  induction code generalizing Reference H with
  | id ctx =>
      rw [execute_id, referenceMarginal_map_decisions]
  | classical application =>
      rw [execute_classical, ExecutionState.mapClassical_referenceMarginal,
        ExecutionState.referenceMarginal_kernelChoice]
  | classicalQuery application =>
      rw [execute_classicalQuery]
      dsimp only [queryStep]
      rw [ExecutionState.mapClassical_referenceMarginal,
        ExecutionState.referenceMarginal_kernelChoice]
  | unitary program =>
      rw [execute_unitary, referenceMarginal_map_decisions,
        ExecutionState.referenceMarginal_applyLocalUnitary]
  | operandGate application =>
      dsimp only [execute, interpret]
      apply DensityOperator.ext
      ext row column
      rw [ExecutionState.referenceMarginal_entry, ExecutionState.referenceMarginal_entry]
      exact application.gateOperands_execute_reference_entry state row column
  | wordQuery application =>
      dsimp only [execute, interpret]
      exact application.wordQuery_execute_referenceMarginal environment state
  | measureZ wire output =>
      rw [execute_measureZ, referenceMarginal_map_decisions,
        ExecutionState.referenceMarginal_measureZ]
  | retain ctx _ _ _ =>
      have impossible := congrArg (fun c => c.keys.length) fixed
      exact absurd impossible (Nat.ne_of_lt (Nat.lt_succ_self ctx.keys.length))
  | prepareZero ctx _ _ _ _ =>
      have impossible := congrArg (fun c => c.keys.length) fixed
      exact absurd impossible (Nat.ne_of_lt (Nat.lt_succ_self ctx.keys.length))
  | workspace ctx key shape fresh body ih =>
      change (State.popWorkspace key shape fresh
        (body.execute environment Reference
          (state.pushWorkspace key shape fresh))).referenceMarginal =
        state.referenceMarginal
      unfold State.popWorkspace
      refine Eq.trans (referenceMarginal_map_decisions _ _) ?_
      exact (ih environment rfl (state.pushWorkspace key shape fresh)).trans
        (referenceMarginal_map_decisions _ _)
  | seq first second firstIH secondIH =>
      subst_vars
      have middle := sameContext_of_seq first second
      rw [execute_seq, State.mapHistory_referenceMarginal,
        secondIH environment middle.symm, firstIH environment middle]
  | ifBit input whenTrue whenFalse trueIH falseIH =>
      exact conditionalPreserving_referenceMarginal (fun store => (store.read input).toBool)
        (fun original => interpret whenTrue environment Reference original)
        (fun original => interpret whenFalse environment Reference original)
        (fun {_} _ original => trueIH environment fixed original)
        (fun {_} _ original => falseIH environment fixed original) state
  | ifOutcome input target whenEqual whenOther equalIH otherIH =>
      exact conditionalPreserving_referenceMarginal
        (fun store => decide ((store.read input).toFin = target))
        (fun original => interpret whenEqual environment Reference original)
        (fun original => interpret whenOther environment Reference original)
        (fun {_} _ original => equalIH environment fixed original)
        (fun {_} _ original => otherIH environment fixed original) state
  | iterate count body bodyIH =>
      exact iterate_referenceMarginal body environment Reference
        (fun {_} _ original => bodyIH environment fixed original) count state
  | embed placement body bodyIH =>
      exact embedPreserving_referenceMarginal placement Reference
        (fun {_} _ original => interpret body environment _ original)
        (fun {_} _ original => bodyIH environment rfl original) state
  | quantumLayoutView view body bodyIH =>
      change (view.join
        (body.execute environment Reference (view.split state))).referenceMarginal = _
      rw [view.join_referenceMarginal, bodyIH environment rfl, view.split_referenceMarginal]
  | parallelClassical join separate first second firstIH secondIH =>
      exact parallelPreserving_referenceMarginal join separate
        (fun {_} _ original => interpret first
          ⟨environment.quantum, join.interpretationLeft environment.classical⟩ _ original)
        (fun {_} _ original => interpret second
          ⟨environment.quantum, join.interpretationRight environment.classical⟩ _ original)
        (fun {_} _ original => firstIH
          ⟨environment.quantum, join.interpretationLeft environment.classical⟩ rfl original)
        (fun {_} _ original => secondIH
          ⟨environment.quantum, join.interpretationRight environment.classical⟩ rfl original) state
  | parallelQuantum join separate first second firstIH secondIH =>
      exact parallelPreserving_referenceMarginal join separate
        (fun {_} _ original => interpret first
          ⟨environment.quantum, join.interpretationLeft environment.classical⟩ _ original)
        (fun {_} _ original => interpret second
          ⟨environment.quantum, join.interpretationRight environment.classical⟩ _ original)
        (fun {_} _ original => firstIH
          ⟨environment.quantum, join.interpretationLeft environment.classical⟩ rfl original)
        (fun {_} _ original => secondIH
          ⟨environment.quantum, join.interpretationRight environment.classical⟩ rfl original) state

/-- Fixed-context execution cannot signal to an arbitrary entangled external reference. -/
lemma execute_referenceMarginal {model : ExecutionModel}
    {pre post : RuntimeCtx model.kind} (code : Circuit model pre post false)
    (environment : model.Environment)
    {Reference : Register} {H : Type} [Fintype H]
    (state : State pre Reference (model.HiddenState × H)) :
    (code.execute environment Reference state).referenceMarginal = state.referenceMarginal :=
  execute_referenceMarginal_of_same_context code environment code.fixed_endpoints state

end

end QuantumAlg.Circuit
