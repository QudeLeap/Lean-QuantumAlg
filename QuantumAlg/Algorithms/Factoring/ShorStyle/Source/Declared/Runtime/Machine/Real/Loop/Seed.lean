/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Loop
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round.Transition
import all QuantumAlg.Core.Execution.Basis.Seeded.Processing

/-! # Every actual capacity-Shor round restores the original bank's physical zero -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityLoop

open Execution ClassicalRoutines CapacityRound

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {width : Nat}
variable {environment : (CapacityQuery.model width).Environment}

private lemma attempt_restores_seed {ctx : RuntimeCtx .quantum}
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (refs : FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History)) :
    BasisSeeded.Holds (next ctx width).quantumLayout.zeroLabel
      ((attempt modulus refs wires).execute environment Reference state) := by
  let first := sampleAllocation ctx width
  let second := parameterAllocation ctx width
  let paid := paidAttempt modulus refs wires
  let sampledState := first.execute environment Reference state
  let entered := second.execute environment Reference sampledState
  have reset := CapacityRound.attempt_seeded (liftSampleRead modulus width)
    (sampleCell ctx width) (parameterCell ctx width) (feedbackAtSample refs)
    (sampleWires wires) environment entered
  exact BasisSeeded.seq (environment := environment) first (second.seq paid) _ state
    (BasisSeeded.seq (environment := environment) second paid _ sampledState reset)

private lemma body_seeded (count : Nat) {ctx : RuntimeCtx .quantum}
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (refs : FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    (seeded : BasisSeeded.Holds ctx.quantumLayout.zeroLabel state) :
    BasisSeeded.Holds (context ctx width count).quantumLayout.zeroLabel
      ((body count modulus refs wires).execute environment Reference state) := by
  induction count generalizing ctx History with
  | zero =>
      change BasisSeeded.Holds ctx.quantumLayout.zeroLabel
        ((Circuit.id (model := CapacityQuery.model width) ctx).execute
          environment Reference state)
      rw [Circuit.execute_id]
      exact BasisSeeded.mapStore _ state seeded id
        (fun entry => (entry.2.1, (entry.2.2, ())))
  | succ count induction =>
      let first := attempt modulus refs wires
      let later := body count (nextInput modulus width) (nextFeedback refs) (nextWires wires)
      exact BasisSeeded.seq (environment := environment) first later _ state
        (induction (nextInput modulus width) (nextFeedback refs) (nextWires wires)
          (first.execute environment Reference state)
          (attempt_restores_seed (environment := environment) modulus refs wires state))

/-- Actual repetition and the paid classical finish preserve physical zero in every store fiber. -/
lemma code_seeded {ctx : RuntimeCtx .quantum} (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : FeedbackRefs ctx width) (wires : (CapacityQuery.layout width).wires =
      ctx.quantumLayout.wires) (count : Nat) {Reference : Register}
    {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    (seeded : BasisSeeded.Holds ctx.quantumLayout.zeroLabel state) :
    BasisSeeded.Holds (context ctx width count).quantumLayout.zeroLabel
      ((code modulus refs wires count).execute environment Reference state) := by
  let repeated := body count modulus refs wires
  let final := finalFeedback count refs
  let action := ClassicalOp.packOption (context ctx width count) (selectorInput final) final.result
  let finish := BitWord.instruction (execution := CapacityQuery.model width) action
  let entered := repeated.execute environment Reference state
  have preserved := body_seeded (environment := environment) count modulus refs wires state seeded
  refine BasisSeeded.seq (environment := environment) repeated finish _ state ?_
  dsimp only [finish]
  rw [BitWord.bitWord_instruction_execute]
  exact BasisSeeded.mapStore _ entered preserved
    (fun store => (BitWord.instructionStep (execution := CapacityQuery.model width) action store).1)
    (fun entry => (entry.2.1, (entry.2.2,
      (BitWord.instructionStep (execution := CapacityQuery.model width) action entry.1).2)))

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityLoop
