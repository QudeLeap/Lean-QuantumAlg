/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Loop
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round.Resources

/-! # Native events of chronological real Shor attempts and the sole paid final pack -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityLoop

open ClassicalRoutines

noncomputable section

private def terminalBudget (width : Nat) : ResourcePool (CapacityQuery.model width) :=
  ResourcePool.singleton (model := CapacityQuery.model width)
    (.classicalOperation (.nominalEncoding (.packOption width)))

/-- The actual chronological loop uses one independently counted native round per attempt. -/
def eventBudget (width count : Nat) : ResourcePool (CapacityQuery.model width) :=
  ResourcePool.scale count (CapacityRound.eventBudget width) + terminalBudget width

variable {width : Nat}

private lemma attempt_pool_le {ctx : RuntimeCtx .quantum}
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : CapacityRound.FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)
    (path : (attempt modulus refs wires).Path) :
    (attempt modulus refs wires).resourcePool path ≤ CapacityRound.eventBudget width := by
  change (paidAttempt modulus refs wires).resourcePool path.2.2 ≤ _
  exact CapacityRound.attempt_pool_le (liftSampleRead modulus width) (sampleCell ctx width)
    (parameterCell ctx width) (feedbackAtSample refs) (sampleWires wires) path.2.2

private lemma body_pool_le (count : Nat) {ctx : RuntimeCtx .quantum}
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : CapacityRound.FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)
    (path : (body count modulus refs wires).Path) :
    (body count modulus refs wires).resourcePool path ≤
      ResourcePool.scale count (CapacityRound.eventBudget width) := by
  induction count generalizing ctx with
  | zero => exact le_rfl
  | succ count induction =>
      let first := attempt modulus refs wires
      let later := body count (nextInput modulus width) (nextFeedback refs) (nextWires wires)
      change ResourcePool.ofList (first.eventTrace path.1 ++ later.eventTrace path.2) ≤ _
      rw [ResourcePool.ofList_append, ResourcePool.scale_succ]
      exact add_le_add (attempt_pool_le modulus refs wires path.1)
        (induction (nextInput modulus width) (nextFeedback refs) (nextWires wires) path.2)

private lemma pack_pool_eq {ctx : RuntimeCtx .quantum} (refs : CapacityRound.FeedbackRefs ctx width)
    (count : Nat) (path : (pack count refs).Path) :
    (pack count refs).resourcePool path = terminalBudget width := by
  let final := finalFeedback count refs
  let action := ClassicalOp.packOption (context ctx width count)
    (.product (.storage final.selector.selection.accepted.toCStorageRef)
      (.storage final.selector.selection.selected.toCStorageRef)) final.result
  let physical := BitWord.instruction (execution := CapacityQuery.model width) action
  have trace := BitWord.bitWord_instruction_eventTrace (execution := CapacityQuery.model width)
    action path
  change ResourcePool.ofList (physical.eventTrace path) = _
  exact (congrArg (ResourcePool.ofList (model := CapacityQuery.model width)) trace).trans rfl

/-- All actual paths of the paid chronological tail satisfy the capacity-only allowance. -/
lemma code_pool_le {ctx : RuntimeCtx .quantum}
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : CapacityRound.FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires) (count : Nat)
    (path : (code modulus refs wires count).Path) :
    (code modulus refs wires count).resourcePool path ≤ eventBudget width count := by
  change ResourcePool.ofList ((body count modulus refs wires).eventTrace path.1 ++
    (pack count refs).eventTrace path.2) ≤ _
  rw [ResourcePool.ofList_append]
  exact add_le_add (body_pool_le count modulus refs wires path.1)
    (pack_pool_eq refs count path.2).le

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityLoop
