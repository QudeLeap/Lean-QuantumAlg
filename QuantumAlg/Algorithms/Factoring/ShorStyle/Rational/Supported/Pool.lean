/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Body.Support
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Uniform.Resources
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.Initialization

/-! # Tighter even native bounds hold on precisely the supported full program paths -/

namespace QuantumAlg.Factoring.ShorStyle.Rational

open Canonical Canonical.DeclaredSource.Runtime Execution ClassicalRoutines
open CapacityRound CapacityLoop

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private def supportedAttemptBudget (N width : Nat) : ResourcePool (CapacityQuery.model width) :=
  if Even N then evenAttemptBudget width else CapacityRound.eventBudget width

private lemma parityAttempt_supported_pool {N width : Nat} {ctx : RuntimeCtx .quantum}
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (refs : FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)
    (path : (parityAttempt modulus refs wires).Path) (support : BranchSupport modulus refs
      wires N path) :
    (parityAttempt modulus refs wires).resourcePool path ≤ supportedAttemptBudget N width := by
  cases path with
  | inl path =>
      rw [supportedAttemptBudget, ite_eq_right support]
      exact CapacityLoop.attempt_pool_le modulus refs wires path
  | inr path =>
      rw [supportedAttemptBudget, ite_eq_left support]
      exact evenAttempt_pool_le modulus refs path

private lemma parityBody_supported_pool {N width : Nat} (count : Nat) :
    ∀ {ctx : RuntimeCtx .quantum} (modulus : CInputRef ctx (.unsignedWord (width + 1)))
      (refs : FeedbackRefs ctx width)
      (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)
      (path : (parityBody count modulus refs wires).Path),
      BodySupport N count modulus refs wires path →
      (parityBody count modulus refs wires).resourcePool path ≤
        ResourcePool.scale count (supportedAttemptBudget N width) := by
  induction count with
  | zero => intros; exact le_rfl
  | succ count induction =>
      intro ctx modulus refs wires path support
      let first := parityAttempt modulus refs wires
      let later := parityBody count (nextInput modulus width) (nextFeedback refs)
        (nextWires wires)
      change ResourcePool.ofList (first.eventTrace path.1 ++ later.eventTrace path.2) ≤ _
      rw [ResourcePool.ofList_append, ResourcePool.scale_succ]
      exact add_le_add (parityAttempt_supported_pool modulus refs wires path.1 support.1)
        (induction (nextInput modulus width) (nextFeedback refs) (nextWires wires)
          path.2 support.2)

private lemma parityCode_supported {N width : Nat} (count : Nat) {ctx : RuntimeCtx .quantum}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : DeclaredSource.RegisterBounds N width)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (refs : FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)
    (frame : FeedbackFrame modulus refs)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    (normalized : state.IsNormalized) (admitted : Admitted declared modulus refs state) :
    let environment := CapacityQuery.environment bounds
    let code := parityCode modulus refs wires count
    let after := code.execute environment Reference state
    ∀ entry, 0 < (after.block entry).mass →
      BodySupport N count modulus refs wires entry.2.2.2.1 := by
  let env := CapacityQuery.environment bounds
  let body := parityBody count modulus refs wires
  let pack := CapacityLoop.pack count refs
  let middle := body.execute env Reference state
  let final := pack.execute env Reference middle
  let middleNorm := (body.execute_mass env Reference state).trans normalized
  let retag (history : (CapacityQuery.model width).HiddenState ×
      ((History × body.Path) × pack.Path)) :=
    (history.1, (history.2.1.1, (history.2.1.2, history.2.2)))
  have sequence := Circuit.execute_seq (environment := env) body pack state
  have first := parityBody_supported declared bounds count ctx modulus refs wires frame
    state normalized admitted
  dsimp only
  intro entry positive
  change 0 < (((body.seq pack).execute env Reference state).block entry).mass at positive
  rw [sequence] at positive
  obtain ⟨source, equal, present⟩ := positive_history_source final retag entry positive
  have path : source.2.2.1.2 = entry.2.2.2.1 := congrArg (·.2.2.2.1) equal
  rw [← path]
  exact execute_preserves_history_support pack env middle middleNorm
    (fun history => BodySupport N count modulus refs wires history.2) first source present

/-- The actual supported run charges the even child only when the borrowed value is even. -/
lemma runAtCount_supported_pool (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
    {N width : Nat} (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : DeclaredSource.RegisterBounds N width) (positive : 0 < width)
    (modulus : CInputRef base (.unsignedWord (width + 1))) (count : Nat)
    {Reference : Register}
    (original : OracleInput (CapacityQuery.model width).classicalOracles base Reference)
    (legal : ∀ entry, 0 < (original.state.block entry).mass → (entry.1.read modulus).toNat = N) :
    let run := runAtCount base noQuantum width positive modulus (count + 1)
    let environment := CapacityQuery.environment bounds
    let entered := original.state.mapClassical (fun entry => (entry.1, (entry.2, entry.1)))
    ∀ entry, 0 < ((run.code.execute environment Reference entered).block entry).mass →
      run.code.resourcePool entry.2.2.2 ≤
        CapacityMachine.initialBudget width +
          (ResourcePool.scale (count + 1) (supportedAttemptBudget N width) +
            CapacityLoop.terminalBudget width) := by
  let environment := CapacityQuery.environment bounds
  let init := CapacityMachine.ready base noQuantum width
  let stored := CapacityMachine.liftInput base noQuantum width modulus
  let refs := CapacityMachine.refs base noQuantum width
  let wires := CapacityMachine.bankWires base noQuantum width
  let rounds := parityBody (count + 1) stored refs wires
  let pack := CapacityLoop.pack (count + 1) refs
  let selected := parityCode stored refs wires (count + 1)
  let entered := original.state.mapClassical (fun entry => (entry.1, (entry.2, entry.1)))
  let initialized := init.execute environment Reference entered
  let final := selected.execute environment Reference initialized
  let retag (history : (CapacityQuery.model width).HiddenState ×
      ((Store base × init.Path) × selected.Path)) :=
    (history.1, (history.2.1.1, (history.2.1.2, history.2.2)))
  have initializedNorm := (init.execute_mass environment Reference entered).trans
    (original.state.mapClassical_normalized original.normalized
      (fun entry => (entry.1, (entry.2, entry.1))))
  have matching (entry) (support : 0 < (entered.block entry).mass) :
      (entry.1.read modulus).toNat = N := by
    obtain ⟨source, same, actual⟩ := (ExecutionState.mapClassical_block_mass_pos_iff
      original.state (fun item => (item.1, (item.2, item.1))) entry).mp support
    rw [← congrArg Prod.fst same]
    exact legal source actual
  have first := CapacityMachine.ready_admitted base noQuantum declared modulus environment entered
    matching
  have support := parityCode_supported (count + 1) declared bounds stored refs wires
    (CapacityMachine.ready_frame base noQuantum width modulus) initialized initializedNorm first
  have sequence := Circuit.execute_seq (environment := environment) init selected entered
  dsimp only
  intro entry mass
  change 0 < (((init.seq selected).execute environment Reference entered).block entry).mass
    at mass
  rw [sequence] at mass
  obtain ⟨source, same, present⟩ := positive_history_source final retag entry mass
  have path : source.2.2.2.1 = entry.2.2.2.2.1 := congrArg (·.2.2.2.2.1) same
  have body := parityBody_supported_pool (count + 1) stored refs wires source.2.2.2.1
    (support source present)
  change ResourcePool.ofList (init.eventTrace entry.2.2.2.1 ++
    (rounds.eventTrace entry.2.2.2.2.1 ++ pack.eventTrace entry.2.2.2.2.2)) ≤ _
  rw [ResourcePool.ofList_append, ResourcePool.ofList_append, ← path]
  exact add_le_add (CapacityMachine.ready_pool_eq base noQuantum width entry.2.2.2.1).le
    (add_le_add body (CapacityLoop.pack_pool_eq refs (count + 1) entry.2.2.2.2.2).le)

end

end QuantumAlg.Factoring.ShorStyle.Rational
