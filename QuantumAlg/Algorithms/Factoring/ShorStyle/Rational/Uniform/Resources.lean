/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Even.Resources
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.ClassicalCounts

/-! # An independent common native allowance for all syntactic rational paths -/

namespace QuantumAlg.Factoring.ShorStyle.Rational

open Canonical Canonical.DeclaredSource.Runtime

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat}

private lemma even_common_le (width : Nat) :
    evenAttemptBudget width ≤ CapacityRound.eventBudget width := by
  have recovery : evenRecoveryBudget width ≤ CapacityRecovery.eventBudget
      (model := CapacityQuery.model width) width := by
    unfold evenRecoveryBudget CapacityRecovery.eventBudget
    exact add_le_add le_rfl (add_le_add le_rfl (ResourcePool.le_max_right _ _))
  unfold evenAttemptBudget CapacityRound.eventBudget
  exact add_le_add ((recovery.trans (Multiset.le_add_left _ _)).trans
    (Multiset.le_add_right _ _)) le_rfl

/-- Both actual children satisfy the common independent pool on every syntactic path. -/
lemma parityAttempt_pool_le (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : CapacityRound.FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)
    (path : (parityAttempt modulus refs wires).Path) :
    (parityAttempt modulus refs wires).resourcePool path ≤ CapacityRound.eventBudget width := by
  cases path with
  | inl actual => exact CapacityLoop.attempt_pool_le modulus refs wires actual
  | inr actual => exact (evenAttempt_pool_le modulus refs actual).trans (even_common_le width)

private lemma parityBody_pool_le (count : Nat) {ctx : RuntimeCtx .quantum}
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : CapacityRound.FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)
    (path : (parityBody count modulus refs wires).Path) :
    (parityBody count modulus refs wires).resourcePool path ≤
      ResourcePool.scale count (CapacityRound.eventBudget width) := by
  induction count generalizing ctx with
  | zero => exact le_rfl
  | succ count induction =>
      let first := parityAttempt modulus refs wires
      let later := parityBody count (CapacityLoop.nextInput modulus width)
        (CapacityLoop.nextFeedback refs) (CapacityLoop.nextWires wires)
      change ResourcePool.ofList (first.eventTrace path.1 ++ later.eventTrace path.2) ≤ _
      rw [ResourcePool.ofList_append, ResourcePool.scale_succ]
      exact add_le_add (parityAttempt_pool_le modulus refs wires path.1)
        (induction (CapacityLoop.nextInput modulus width) (CapacityLoop.nextFeedback refs)
          (CapacityLoop.nextWires wires) path.2)

private lemma parityCode_pool_le (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : CapacityRound.FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires) (count : Nat)
    (path : (parityCode modulus refs wires count).Path) :
    (parityCode modulus refs wires count).resourcePool path ≤
      CapacityLoop.eventBudget width count := by
  change ResourcePool.ofList ((parityBody count modulus refs wires).eventTrace path.1 ++
    (CapacityLoop.pack count refs).eventTrace path.2) ≤ _
  rw [ResourcePool.ofList_append]
  exact add_le_add (parityBody_pool_le count modulus refs wires path.1)
    (CapacityLoop.pack_pool_eq refs count path.2).le

/-- The same complete uniform run has a common allowance without an input or support premise. -/
lemma runAtCount_pool_le (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
    (width : Nat) (positive : 0 < width) (modulus : CInputRef base (.unsignedWord (width + 1)))
    (count : Nat) (path : (runAtCount base noQuantum width positive modulus count).code.Path) :
    (runAtCount base noQuantum width positive modulus count).code.resourcePool path ≤
      CapacityMachine.eventBudget width count := by
  cases count with
  | zero => exact (CapacityMachine.empty_pool_eq base noQuantum width positive path).le
  | succ count =>
      let initial := CapacityMachine.ready base noQuantum width
      let stored := CapacityMachine.liftInput base noQuantum width modulus
      let feedback := CapacityMachine.refs base noQuantum width
      let wires := CapacityMachine.bankWires base noQuantum width
      let loop := parityCode stored feedback wires (count + 1)
      change ResourcePool.ofList (initial.eventTrace path.1 ++ loop.eventTrace path.2) ≤ _
      rw [ResourcePool.ofList_append]
      exact add_le_add (CapacityMachine.ready_pool_eq base noQuantum width path.1).le
        (parityCode_pool_le stored feedback wires (count + 1) path.2)

end

end QuantumAlg.Factoring.ShorStyle.Rational
