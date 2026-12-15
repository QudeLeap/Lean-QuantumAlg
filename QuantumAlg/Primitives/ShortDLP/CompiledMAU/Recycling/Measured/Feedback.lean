/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Construction
import all QuantumAlg.Core.Execution.Classical.Composition.Unitary
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Algorithm.ExecutionState.Unitary
import all QuantumAlg.Core.Execution.Selected.Conditional
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Feedback.Identity

/-!
# Actual stored feedback and its complete deterministic native record

Every fixed comparison reads its original retained exponent cell. The complete
native operator product and chronological path are derived from the actual
prefix interpreter, with every old Store/history/reference block retained
[G25, main.tex:199-295,354-360].
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured

noncomputable section

open Execution

local instance {A : Type} : DecidableEq A := Classical.decEq A
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (m ell width : Nat)

private abbrev Context := context base noQuantum m ell width

/-- The stored value selects and records one complete native child. -/
def feedbackBitPath (inverse : Bool) (separation : Nat)
    (previous : CWriteRef (Context base noQuantum m ell width) (.finite 2))
    (store : Store (Context base noQuantum m ell width)) :
    (feedbackBit base noQuantum m ell width inverse separation previous).Path :=
  if decide ((store.read (.storage previous.toCStorageRef)).toFin = (1 : Fin 2)) then
    Sum.inl ()
  else Sum.inr ()

/-- Each path contains precisely the values read from the original retained output cells. -/
def feedbackPath (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (Context base noQuantum m ell width) (.finite 2))
    (position : Fin bits) : (count : Nat) → (bounded : count ≤ position.val) →
      Store (Context base noQuantum m ell width) →
        (feedbackPrefix base noQuantum m ell width inverse outputs position count bounded).Path
  | 0, _, _ => ()
  | count + 1, bounded, store =>
      (feedbackPath inverse outputs position count (by omega) store,
        feedbackBitPath base noQuantum m ell width inverse (position.val - count - 1)
          (outputs ⟨count, by have bound := position.isLt; omega⟩) store)

/-- Product of exactly the native phase operators selected by the same actual Store. -/
def feedbackAction (environment : OracleModel.empty.Interpretation) (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (Context base noQuantum m ell width) (.finite 2))
    (position : Fin bits) : (count : Nat) → count ≤ position.val →
      Store (Context base noQuantum m ell width) →
        UnitaryOperator (Context base noQuantum m ell width).register
  | 0, _, _ => 1
  | count + 1, bounded, store =>
      ((feedbackProgram base noQuantum m ell width inverse (position.val - count - 1)
        (store.read (.storage
          (outputs ⟨count, by have bound := position.isLt; omega⟩).toCStorageRef))).matrix
            environment) *
        feedbackAction environment inverse outputs position count (by omega) store

private lemma change_unitary_record {Input Output : Type} [Fintype Input] [Fintype Output]
    {R : Register} (state : ExecutionState Input R)
    (selected expected : Input → UnitaryOperator R) (selectedRecord expectedRecord : Input → Output)
    (sameOperator : ∀ entry, selected entry = expected entry)
    (sameRecord : ∀ entry, selectedRecord entry = expectedRecord entry)
    {firstDecision secondDecision : DecidableEq Output} :
    @ExecutionState.mapClassical Input Output _ _ R firstDecision
      (state.applyUnitary selected) selectedRecord =
    @ExecutionState.mapClassical Input Output _ _ R secondDecision
      (state.applyUnitary expected) expectedRecord := by
  have acted := ExecutionState.applyUnitary_congr_on_positive state selected expected
    (fun entry _ => sameOperator entry)
  exact (congrArg (fun current : ExecutionState Input R =>
    @ExecutionState.mapClassical Input Output _ _ R firstDecision
      current selectedRecord) acted).trans
      (ExecutionState.executionState_mapClassical_congr _ (funext sameRecord))

private lemma same_choice_path {answer : Prop} (first second : Decidable answer) :
    (if @decide answer first then (Sum.inl () : Unit ⊕ Unit) else Sum.inr ()) =
      (if @decide answer second then Sum.inl () else Sum.inr ()) := by
  cases Subsingleton.elim first second
  rfl

/-- The actual feedback branch executes exactly its selected native unitary and real path. -/
lemma feedbackBit_execute (inverse : Bool) (separation : Nat)
    (previous : CWriteRef (Context base noQuantum m ell width) (.finite 2))
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State (Context base noQuantum m ell width) Reference
      (model.HiddenState × History)) :
    (feedbackBit base noQuantum m ell width inverse separation previous).execute environment
      Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((feedbackProgram base noQuantum m ell width inverse separation
          (entry.1.read (.storage previous.toCStorageRef))).matrix environment.quantum)
          (1 : UnitaryOperator Reference)).mapClassical
        (fun entry => (entry.1, (entry.2.1, (entry.2.2,
          feedbackBitPath base noQuantum m ell width inverse separation previous entry.1)))) := by
  let input : CInputRef (Context base noQuantum m ell width) (.finite 2) :=
    .storage previous.toCStorageRef
  let phase := feedbackProgram base noQuantum m ell width inverse separation (.finite 1)
  let neutral := feedbackProgram base noQuantum m ell width inverse separation (.finite 0)
  have executed :=
    Circuit.ifOutcomeUnitary_execute (allowAllocation := false) input 1 phase neutral
      environment state
  have selected (value : CShape.Value (.finite 2))
      (decision : Decidable (value.toFin = (1 : Fin 2))) :
      (if @decide (value.toFin = (1 : Fin 2)) decision then phase else neutral) =
        feedbackProgram base noQuantum m ell width inverse separation value := by
    cases value with
    | finite bit =>
        change Decidable (bit = 1) at decision
        by_cases active : bit = 1
        · subst bit
          cases decision with
          | isTrue _ => rfl
          | isFalse different => exact (different rfl).elim
        · have zero : bit = 0 := by
            apply Fin.ext
            have different : bit.val ≠ 1 := fun same => active (Fin.ext same)
            have bounded : bit.val < 2 := bit.isLt
            change bit.val = 0
            omega
          subst bit
          cases decision with
          | isTrue impossible => exact (active impossible).elim
          | isFalse _ => rfl
  have operator_eq (entry : Store (Context base noQuantum m ell width) ×
      (model.HiddenState × History))
      (decision : Decidable ((entry.1.read input).toFin = (1 : Fin 2))) :
      UnitaryOperator.prodTensor
        ((if @decide ((entry.1.read input).toFin = (1 : Fin 2)) decision then phase
          else neutral).matrix environment.quantum) (1 : UnitaryOperator Reference) =
      UnitaryOperator.prodTensor
        ((feedbackProgram base noQuantum m ell width inverse separation (entry.1.read input)).matrix
          environment.quantum) (1 : UnitaryOperator Reference) :=
    congrArg (fun program : UnitaryCircuit AlgorithmGate.model .empty
      (Context base noQuantum m ell width).quantumLayout => UnitaryOperator.prodTensor
      (program.matrix environment.quantum) (1 : UnitaryOperator Reference))
      (selected (entry.1.read input) decision)
  refine executed.trans ?_
  apply change_unitary_record
  · intro entry
    exact operator_eq entry _
  · intro entry
    unfold feedbackBitPath
    exact congrArg (fun path : Unit ⊕ Unit =>
      (entry.1, (entry.2.1, (entry.2.2, path)))) (same_choice_path _ _)

/-- The complete actual feedback prefix preserves the Store and all coherent reference blocks. -/
lemma feedbackPrefix_execute (inverse : Bool) {bits : Nat}
    (outputs : Fin bits → CWriteRef (Context base noQuantum m ell width) (.finite 2))
    (position : Fin bits) (count : Nat) (bounded : count ≤ position.val)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State (Context base noQuantum m ell width) Reference
      (model.HiddenState × History)) :
    (feedbackPrefix base noQuantum m ell width inverse outputs position count bounded).execute
      environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (feedbackAction base noQuantum m ell width environment.quantum inverse outputs position
          count bounded entry.1) (1 : UnitaryOperator Reference)).mapClassical
        (fun entry => (entry.1, (entry.2.1, (entry.2.2,
          feedbackPath base noQuantum m ell width inverse outputs position count bounded
            entry.1)))) := by
  induction count generalizing Reference History with
  | zero =>
      simp only [feedbackPrefix, feedbackAction, feedbackPath, Recycling.tensor_one,
        Recycling.applyUnitary_one]
      exact (Circuit.execute_id environment state).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)
  | succ count induction =>
      let previous := outputs ⟨count, by have bound := position.isLt; omega⟩
      have composed := Circuit.execute_sequenceStoreUnitaryRecord
        (feedbackPrefix base noQuantum m ell width inverse outputs position count (by omega))
        (feedbackBit base noQuantum m ell width inverse (position.val - count - 1) previous)
        (fun store => (store,
          feedbackPath base noQuantum m ell width inverse outputs position count (by omega) store))
        (fun store => (store, feedbackBitPath base noQuantum m ell width inverse
          (position.val - count - 1) previous store))
        (feedbackAction base noQuantum m ell width environment.quantum inverse outputs position
          count (by omega))
        (fun store => (feedbackProgram base noQuantum m ell width inverse
          (position.val - count - 1) (store.read (.storage previous.toCStorageRef))).matrix
            environment.quantum) environment
        (fun reference _ _ original => induction (by omega) reference original)
        (fun reference _ _ original =>
          feedbackBit_execute base noQuantum m ell width inverse (position.val - count - 1)
            previous environment reference original)
        Reference state
      exact composed

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured
