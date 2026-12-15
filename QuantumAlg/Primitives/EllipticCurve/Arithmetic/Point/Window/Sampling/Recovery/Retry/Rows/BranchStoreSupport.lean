/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.State.Density
import all QuantumAlg.Core.Execution.State.Support
import all QuantumAlg.Core.Execution.Classical.Branch
import all QuantumAlg.Core.Execution.Classical.Composition.Control

/-! # A physical bit conditional preserves a supported Store predicate. -/

namespace QuantumAlg.Execution

open scoped BigOperators

noncomputable section

private def SupportedStores {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {R : Register} {History : Type} [Fintype History]
    (state : State ctx R History) (property : Store ctx → Prop) : Prop :=
  ∀ record, 0 < (state.block record).mass → property record.1

private lemma supported_stores_select_classical {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {R : Register} {History : Type} [Fintype History]
    (state : State ctx R History) (decision : Store ctx → Bool)
    (property : Store ctx → Prop) (kept : SupportedStores state property)
    (choice : Bool) :
    SupportedStores (state.selectClassical (fun entry => decision entry.1) choice) property := by
  intro record positive
  by_cases taken : decision record.1 = choice
  · apply kept record
    simpa only [ExecutionState.selectClassical_block, ite_eq_left taken] using positive
  · simp only [ExecutionState.selectClassical_block, ite_eq_right taken,
      DensityOperator.zero_mass, lt_irrefl] at positive

attribute [local irreducible] Circuit.execute Circuit.pathFintype ExecutionState.selectClassical

-- The conditional read support proof compares two histories with dependent circuit paths.
private lemma supported_stores_if_bit
    {model : ExecutionModel} {ctx : RuntimeCtx model.kind} {R : Register}
    {History : Type} [Fintype History]
    (environment : model.Environment) (flag : CInputRef ctx .bit)
    (first last : Circuit model ctx ctx true) (property : Store ctx → Prop)
    (firstKeeps : ∀ (before : State ctx R (model.HiddenState × History)),
      SupportedStores before property →
        SupportedStores (first.execute environment R before) property)
    (lastKeeps : ∀ (before : State ctx R (model.HiddenState × History)),
      SupportedStores before property →
        SupportedStores (last.execute environment R before) property)
    (state : State ctx R (model.HiddenState × History))
    (kept : SupportedStores state property) :
    SupportedStores ((Circuit.ifBit flag first last).execute environment R state) property := by
  let read (store : Store ctx) := (store.read flag).toBool
  let part (choice : Bool) := state.selectClassical (fun entry => read entry.1) choice
  let branch (choice : Bool) :=
    Circuit.conditionalClassicalPart environment first last choice (part choice)
  have good (choice : Bool) : SupportedStores (branch choice) property := by
    have before := supported_stores_select_classical state read property kept choice
    cases choice with
    | false =>
      exact State.supported_store_mapHistory (last.execute environment R (part false))
        (fun hist => (hist.1, (hist.2.1, Sum.inr hist.2.2))) property
        (lastKeeps (part false) before)
    | true =>
      exact State.supported_store_mapHistory (first.execute environment R (part true))
        (fun hist => (hist.1, (hist.2.1, Sum.inl hist.2.2))) property
        (firstKeeps (part true) before)
  intro record positive
  by_contra invalid
  have zero (choice : Bool) : (branch choice).block record = DensityOperator.zero _ := by
    apply DensityOperator.eq_zero_of_mass_eq_zero
    exact le_antisymm (le_of_not_gt (fun live => invalid (good choice record live)))
      (DensityOperator.mass_nonneg _)
  have matrix := Circuit.execute_ifBit_classical_block environment flag first last state record
  have empty : ((Circuit.ifBit flag first last).execute environment R state).block record =
      DensityOperator.zero _ := by
    apply DensityOperator.ext
    rw [matrix]
    change (∑ choice, ((branch choice).block record).matrix) = _
    simp only [zero, DensityOperator.zero_matrix, Finset.sum_const_zero]
  rw [empty, DensityOperator.zero_mass] at positive
  exact (lt_irrefl _ positive).elim

end
end QuantumAlg.Execution
