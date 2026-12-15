/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Basis.Seeded.Allocation
import all QuantumAlg.Core.Execution.Basis.Seeded.Record
import all QuantumAlg.Core.Execution.Circuit.ClassicalTag.Control
import all QuantumAlg.Core.Execution.Interpret.Laws

/-! # A common complete basis state for both arms of a stored bit test -/

namespace QuantumAlg.Execution.BasisSeeded

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
  {Reference : Register} {History : Type} [Fintype History]

private lemma holds_of_blocks {kind : ProblemKind} {post : RuntimeCtx kind}
    (seed : post.register.Index)
    {Label : Type} [Fintype Label] (state : State post Reference Label)
    (entryZero : ∀ entry left right leftRef rightRef, ¬ (left = seed ∧ right = seed) →
      (state.block entry).matrix (left, leftRef) (right, rightRef) = 0) :
    Holds seed state := by
  intro store left right leftRef rightRef
  by_cases supported : left = seed ∧ right = seed
  · rcases supported with ⟨rfl, rfl⟩
    simp
  · rw [ite_eq_right supported, ← store_matrix, ExecutionState.mapClassical_block_matrix,
      Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro entry _
    rw [Matrix.ite_apply, Matrix.zero_apply, entryZero _ _ _ _ _ supported, ite_self]

/-- Each branch may establish the same local basis label on a different selected input.
The actual execution retains the original service state and tags each branch path. -/
lemma ifBit (flag : CInputRef pre .bit) (yes no : Circuit model pre post)
    (environment : model.Environment) (seed : post.register.Index)
    (state : State pre Reference (model.HiddenState × History))
    (onYes : ∀ part : State pre Reference (model.HiddenState × History),
      Holds seed (yes.execute environment Reference part))
    (onNo : ∀ part : State pre Reference (model.HiddenState × History),
      Holds seed (no.execute environment Reference part)) :
    Holds seed ((Circuit.ifBit flag yes no).execute environment Reference state) := by
  let read (store : Store pre) := (store.read flag).toBool
  let first : Preserving model.HiddenState pre post Reference yes.Path :=
    interpret yes environment Reference
  let second : Preserving model.HiddenState pre post Reference no.Path :=
    interpret no environment Reference
  let part (choice : Bool) := state.selectClassical (fun entry => read entry.1) choice
  have branch (choice : Bool) :
      Holds seed (tagConditionalRun first second choice (part choice)) := by
    cases choice with
    | false =>
      exact mapHistory seed _ (onNo (part false))
        (fun entry => (entry.1, (entry.2.1, Sum.inr entry.2.2)))
    | true =>
      exact mapHistory seed _ (onYes (part true))
        (fun entry => (entry.1, (entry.2.1, Sum.inl entry.2.2)))
  refine holds_of_blocks seed _ ?_
  intro entry left right leftRef rightRef outside
  have tagged := conditionalPreserving_tag_block read first second state entry
  exact (congrArg (fun matrix : HilbertOperator (post.register.prod Reference) =>
    matrix (left, leftRef) (right, rightRef)) tagged).trans (by
      rw [Matrix.sum_apply]
      exact Finset.sum_eq_zero (fun choice _ =>
        block_entry_zero seed _ (branch choice) entry left right leftRef rightRef outside))

end

end QuantumAlg.Execution.BasisSeeded
