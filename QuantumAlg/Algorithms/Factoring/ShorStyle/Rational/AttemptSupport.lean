/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Parity.Selection
import all QuantumAlg.Core.Execution.State.Support

/-! # Supported rational attempts carry exactly their physically selected child -/

namespace QuantumAlg.Factoring.ShorStyle.Rational

open Canonical Canonical.DeclaredSource.Runtime Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private lemma positive_history_source {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference : Register} {H K : Type} [Fintype H] [Fintype K]
    (source : State ctx Reference H) (retag : H → K) (output : Store ctx × K)
    (positive : 0 < ((source.mapHistory retag).block output).mass) :
    ∃ previous : Store ctx × H,
      (previous.1, retag previous.2) = output ∧ 0 < (source.block previous).mass := by
  unfold State.mapHistory at positive
  exact (ExecutionState.mapClassical_block_mass_pos_iff source
    (fun entry => (entry.1, retag entry.2)) output).1 positive

private abbrev BranchSupport {ctx : RuntimeCtx .quantum} {width : Nat}
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : CapacityRound.FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)
    (N : Nat) (path : (parityAttempt modulus refs wires).Path) : Prop :=
  match path with
  | Sum.inl _ => ¬ Even N
  | Sum.inr _ => Even N

/-- On an admissible stored modulus, support comes exclusively from the matching actual child. -/
lemma parityAttempt_supported {ctx : RuntimeCtx .quantum} {width N : Nat}
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : CapacityRound.FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)
    (environment : (CapacityQuery.model width).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    (legal : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (output : Store (CapacityLoop.next ctx width) × ((CapacityQuery.model width).HiddenState ×
      (History × (parityAttempt modulus refs wires).Path)))
    (positive : 0 < (((parityAttempt modulus refs wires).execute environment Reference
      state).block output).mass) : BranchSupport modulus refs wires N output.2.2.2 := by
  let evenCode := evenAttempt modulus refs
  let oddCode := CapacityLoop.attempt modulus refs wires
  have decided := parityAttempt_execute modulus refs wires environment Reference state legal
  rw [decided] at positive
  by_cases even : Even N
  · rw [ite_eq_left even] at positive
    let executed := evenCode.execute environment Reference state
    let retag (value : (CapacityQuery.model width).HiddenState × (History × evenCode.Path)) :
        (CapacityQuery.model width).HiddenState ×
          (History × (parityAttempt modulus refs wires).Path) :=
      (value.1, (value.2.1, Sum.inr value.2.2))
    have retained : 0 < ((executed.mapHistory retag).block output).mass := positive
    obtain ⟨before, same, _⟩ := positive_history_source executed retag output retained
    have actual : Sum.inr before.2.2.2 = output.2.2.2 := congrArg (·.2.2.2) same
    rw [← actual]
    exact even
  · rw [ite_eq_right even] at positive
    let executed := oddCode.execute environment Reference state
    let retag (value : (CapacityQuery.model width).HiddenState × (History × oddCode.Path)) :
        (CapacityQuery.model width).HiddenState ×
          (History × (parityAttempt modulus refs wires).Path) :=
      (value.1, (value.2.1, Sum.inl value.2.2))
    have retained : 0 < ((executed.mapHistory retag).block output).mass := positive
    obtain ⟨before, same, _⟩ := positive_history_source executed retag output retained
    have actual : Sum.inl before.2.2.2 = output.2.2.2 := congrArg (·.2.2.2) same
    rw [← actual]
    exact even

end

end QuantumAlg.Factoring.ShorStyle.Rational
