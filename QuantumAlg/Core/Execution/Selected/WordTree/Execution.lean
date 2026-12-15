/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Selected.WordTree
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.Classical.Branch
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-! # Complete output blocks of the literal stored-word selection tree -/

namespace QuantumAlg.Circuit.WordTree

open Execution
open scoped BigOperators

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {model : ExecutionModel} {pre post : RuntimeCtx model.kind} {allowAllocation : Bool}
  {Reference : Register} {History : Type} [Fintype History]

/-- Injective record changes preserve each complete density block at its image. -/
lemma mapHistory_block_matrix {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {A B : Type} [Fintype A] [Fintype B] (state : State ctx Reference A)
    (encode : A → B) (injective : Function.Injective encode) (store : Store ctx) (record : A) :
    ((state.mapHistory encode).block (store, encode record)).matrix =
      (state.block (store, record)).matrix := by
  have same (entry : Store ctx × A) :
      (entry.1, encode entry.2) = (store, encode record) ↔ entry = (store, record) := by
    rcases entry with ⟨entryStore, entryRecord⟩
    simp only [Prod.mk.injEq, injective.eq_iff]
  simp only [State.mapHistory, ExecutionState.mapClassical_block_matrix, same,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma mapHistory_block_empty {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {A B : Type} [Fintype A] [Fintype B] (state : State ctx Reference A) (encode : A → B)
    (store : Store ctx) (record : B) (absent : ∀ original, encode original ≠ record) :
    ((state.mapHistory encode).block (store, record)).matrix = 0 := by
  have different (entry : Store ctx × A) :
      (entry.1, encode entry.2) ≠ (store, record) := by
    intro equal
    exact absent entry.2 (congrArg Prod.snd equal)
  simp only [State.mapHistory, ExecutionState.mapClassical_block_matrix, different,
    ite_false, Finset.sum_const_zero]

private def bitFiber (input : CInputRef pre .bit)
    (state : State pre Reference (model.HiddenState × History)) (choice : Bool) :
    State pre Reference (model.HiddenState × History) :=
  state.selectClassical (fun entry => (entry.1.read input).toBool) choice

private lemma ifBit_block_matrix (input : CInputRef pre .bit)
    (yes no : Circuit model pre post allowAllocation) (environment : model.Environment)
    (state : State pre Reference (model.HiddenState × History))
    (store : Store post) (hidden : model.HiddenState) (history : History)
    (path : yes.Path ⊕ no.Path) :
    (((.ifBit input yes no : Circuit model pre post allowAllocation).execute
      environment Reference state).block (store, (hidden, (history, path)))).matrix =
      match path with
      | .inl child =>
        ((yes.execute environment Reference (bitFiber input state true)).block
          (store, (hidden, (history, child)))).matrix
      | .inr child =>
        ((no.execute environment Reference (bitFiber input state false)).block
          (store, (hidden, (history, child)))).matrix := by
  let left := yes.execute environment Reference (bitFiber input state true)
  let right := no.execute environment Reference (bitFiber input state false)
  let inl (record : model.HiddenState × (History × yes.Path)) :
      model.HiddenState × (History × (yes.Path ⊕ no.Path)) :=
    (record.1, (record.2.1, .inl record.2.2))
  let inr (record : model.HiddenState × (History × no.Path)) :
      model.HiddenState × (History × (yes.Path ⊕ no.Path)) :=
    (record.1, (record.2.1, .inr record.2.2))
  have left_injective : Function.Injective inl := by
    rintro ⟨leftHidden, leftHistory, leftPath⟩ ⟨rightHidden, rightHistory, rightPath⟩ equal
    simpa only [inl, Prod.mk.injEq, Sum.inl.injEq] using equal
  have right_injective : Function.Injective inr := by
    rintro ⟨leftHidden, leftHistory, leftPath⟩ ⟨rightHidden, rightHistory, rightPath⟩ equal
    simpa only [inr, Prod.mk.injEq, Sum.inr.injEq] using equal
  rw [Circuit.execute_ifBit]
  change (∑ choice : Bool,
    ((match choice with
      | true => (yes.execute environment Reference (bitFiber input state choice)).mapHistory inl
      | false =>
        (no.execute environment Reference (bitFiber input state choice)).mapHistory inr).block
      (store, (hidden, (history, path)))).matrix) = _
  cases path with
  | inl child =>
    have selected := mapHistory_block_matrix left inl left_injective store (hidden, history, child)
    have other := mapHistory_block_empty right inr store (inl (hidden, history, child))
      (fun _ equal => nomatch congrArg (fun record => record.2.2) equal)
    simp only [Fintype.sum_bool]
    exact (congrArg₂ (· + ·) selected other).trans (add_zero _)
  | inr child =>
    have selected := mapHistory_block_matrix right inr right_injective store
      (hidden, history, child)
    have other := mapHistory_block_empty left inl store (inr (hidden, history, child))
      (fun _ equal => nomatch congrArg (fun record => record.2.2) equal)
    simp only [Fintype.sum_bool]
    exact (congrArg₂ (· + ·) other selected).trans (zero_add _)

/-- Restrict the state to one input label, retaining every complete selected block. -/
def labelFiber (width : Nat) (inputs : Fin width → CInputRef pre .bit)
    (state : State pre Reference (model.HiddenState × History)) (label : Label width) :
    State pre Reference (model.HiddenState × History) :=
  state.selectClassical (fun entry => readLabel width inputs entry.1) label

private def emptyLabel : Label 0 := ()

private def prependLabel {width : Nat} (head : Bool) (tail : Label width) : Label (width + 1) :=
  (head, tail)

private lemma labelFiber_zero (inputs : Fin 0 → CInputRef pre .bit)
    (state : State pre Reference (model.HiddenState × History)) :
    labelFiber 0 inputs state () = state := by
  apply ExecutionState.ext
  intro entry
  have block := ExecutionState.selectClassical_block (D := Label 0) state
    (fun original => readLabel 0 inputs original.1) emptyLabel entry
  exact block.trans (ite_eq_left rfl)

private lemma labelFiber_succ (width : Nat) (inputs : Fin (width + 1) → CInputRef pre .bit)
    (state : State pre Reference (model.HiddenState × History))
    (head : Bool) (tail : Label width) :
    labelFiber width (fun index => inputs index.succ) (bitFiber (inputs 0) state head) tail =
      labelFiber (width + 1) inputs state (head, tail) := by
  apply ExecutionState.ext
  intro entry
  have pair_read : readLabel (width + 1) inputs entry.1 = prependLabel head tail ↔
      (entry.1.read (inputs 0)).toBool = head ∧
        readLabel width (fun index => inputs index.succ) entry.1 = tail := by
    change ((entry.1.read (inputs 0)).toBool,
      readLabel width (fun index => inputs index.succ) entry.1) = (head, tail) ↔ _
    simp only [Prod.mk.injEq]
  have complete := ExecutionState.selectClassical_block (D := Label (width + 1)) state
    (fun original => readLabel (width + 1) inputs original.1) (prependLabel head tail) entry
  refine Eq.trans ?_ complete.symm
  simp only [labelFiber, bitFiber, ExecutionState.selectClassical_block, pair_read]
  by_cases first : (entry.1.read (inputs 0)).toBool = head <;>
    by_cases rest : readLabel width (fun index => inputs index.succ) entry.1 = tail <;>
    simp [first, rest]

/-- The selected child receives the exact input-word fiber of the arbitrary original state.
The output block has the same Store, service, prior history, Reference and complete child path. -/
lemma execute_block (width : Nat) (environment : model.Environment)
    (store : Store post) (hidden : model.HiddenState) (history : History) :
    ∀ (inputs : Fin width → CInputRef pre .bit)
      (arms : Label width → Circuit model pre post allowAllocation)
      (state : State pre Reference (model.HiddenState × History))
      (label : Label width) (path : (arms label).Path),
      ((code width inputs arms).execute environment Reference state).block
          (store, (hidden, (history, (paths width inputs arms).symm ⟨label, path⟩))) =
        ((arms label).execute environment Reference (labelFiber width inputs state label)).block
          (store, (hidden, (history, path))) := by
  induction width with
  | zero =>
    intro inputs arms state label path
    cases label
    rw [labelFiber_zero]
    rfl
  | succ width ih =>
    intro inputs arms state label path
    rcases label with ⟨head, tail⟩
    let rest : Fin width → CInputRef pre .bit := fun index => inputs index.succ
    let yes : Label width → Circuit model pre post allowAllocation :=
      fun child => arms (true, child)
    let no : Label width → Circuit model pre post allowAllocation :=
      fun child => arms (false, child)
    apply DensityOperator.ext
    cases head with
    | false =>
      change (((Circuit.ifBit (inputs 0) (code width rest yes) (code width rest no)).execute
        environment Reference state).block
        (store, (hidden, (history, .inr ((paths width rest no).symm ⟨tail, path⟩))))).matrix = _
      rw [ifBit_block_matrix]
      have child := ih rest no (bitFiber (inputs 0) state false) tail path
      rw [labelFiber_succ width inputs state false tail] at child
      exact congrArg DensityOperator.matrix child
    | true =>
      change (((Circuit.ifBit (inputs 0) (code width rest yes) (code width rest no)).execute
        environment Reference state).block
        (store, (hidden, (history, .inl ((paths width rest yes).symm ⟨tail, path⟩))))).matrix = _
      rw [ifBit_block_matrix]
      have child := ih rest yes (bitFiber (inputs 0) state true) tail path
      rw [labelFiber_succ width inputs state true tail] at child
      exact congrArg DensityOperator.matrix child

end

end QuantumAlg.Circuit.WordTree
