/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Loop.Seed
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Loop.Placement
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round.Frame
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Observation.Pullback

/-! # Final Store weights pulled through the exact chronological Shor attempts -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound

open Execution ClassicalRoutines

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- Actual completion and feedback compose the Store-weighted observation of the actual draw. -/
lemma attempt_reference_pullback {N width : Nat} (bounds : RegisterBounds N width)
    {ctx : RuntimeCtx .quantum} (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CWriteRef ctx (Sampler.Capacity.SampleShape width))
    (parameter : CWriteRef ctx (ParameterShape width)) (refs : FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)
    (frame : FeedbackFrame modulus refs) {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    (seeded : BasisSeeded.Holds ctx.quantumLayout.zeroLabel state)
    (weight : Store (Readout ctx width) → ℂ) :
    ∃ before : Store ctx → ℂ, ∀ left right : Reference.Index,
      ExecutionState.referenceFiberSum
        ((attempt modulus sample parameter refs wires).execute
          (CapacityQuery.environment bounds) Reference state)
        (fun entry _ => weight entry.1) left right =
      ExecutionState.referenceFiberSum state (fun entry _ => before entry.1) left right := by
  let environment := CapacityQuery.environment bounds
  let liftedModulus := CapacityObservation.liftInput ctx width modulus
  let liftedParameter := CapacityObservation.liftInput ctx width (FirstAccepted.cellRead parameter)
  let phase := FirstAccepted.cellRead (CapacityObservation.phaseRef ctx width)
  let result := (liftFeedback refs).result
  have liftedFrame := liftFeedback_frame modulus refs frame
  obtain ⟨record, executes, _⟩ := recover_read_other liftedModulus liftedParameter phase result
    environment liftedModulus liftedFrame.resultModulus
  let following := fun store => weight (feedbackRecord refs (record store).1).1
  obtain ⟨before, reference⟩ := CapacityObservation.code_reference_pullback ctx width wires bounds
    modulus sample parameter following state seeded
  refine ⟨before, fun left right => ?_⟩
  exact (attempt_reference modulus sample parameter refs wires environment record executes
    state weight left right).trans (reference left right)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityLoop

open Execution ClassicalRoutines CapacityRound

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private lemma attempt_weight {N width : Nat} (bounds : RegisterBounds N width)
    {ctx : RuntimeCtx .quantum} (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)
    (frame : FeedbackFrame modulus refs) {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    (seeded : BasisSeeded.Holds ctx.quantumLayout.zeroLabel state)
    (weight : Store (next ctx width) → ℂ) :
    ∃ before : Store ctx → ℂ, ∀ left right : Reference.Index,
      ExecutionState.referenceFiberSum
        ((attempt modulus refs wires).execute (CapacityQuery.environment bounds) Reference state)
        (fun entry _ => weight entry.1) left right =
      ExecutionState.referenceFiberSum state (fun entry _ => before entry.1) left right := by
  let environment := CapacityQuery.environment bounds
  let first := sampleAllocation ctx width
  let second := parameterAllocation ctx width
  let paid := paidAttempt modulus refs wires
  let sampledState := first.execute environment Reference state
  let entered := second.execute environment Reference sampledState
  have seededFirst := BasisSeeded.retain (environment := environment)
    (model := CapacityQuery.model width) ctx.quantumLayout.zeroLabel state seeded
    ctx.canonicalFreshKey (Sampler.Capacity.SampleShape width) ctx.canonicalFreshKey_fresh
  have seededSecond := BasisSeeded.retain (environment := environment)
    (model := CapacityQuery.model width) (sampled ctx width).quantumLayout.zeroLabel
    sampledState seededFirst (sampled ctx width).canonicalFreshKey (ParameterShape width)
    (sampled ctx width).canonicalFreshKey_fresh
  obtain ⟨pull, actual⟩ := CapacityRound.attempt_reference_pullback bounds
    (liftSampleRead modulus width) (sampleCell ctx width) (parameterCell ctx width)
    (feedbackAtSample refs) (sampleWires wires) (feedbackAtSample_frame modulus refs frame)
    entered seededSecond weight
  let pullSecond := fun store : Store (sampled ctx width) => pull
    (store.pushRetained (sampled ctx width).canonicalFreshKey (ParameterShape width)
      (sampled ctx width).canonicalFreshKey_fresh)
  refine ⟨fun store => pullSecond (store.pushRetained ctx.canonicalFreshKey
    (Sampler.Capacity.SampleShape width) ctx.canonicalFreshKey_fresh), ?_⟩
  intro left right
  refine (Circuit.referenceFiberSum_execute_seq first (second.seq paid) environment state
    weight left right).trans ?_
  refine (Circuit.referenceFiberSum_execute_seq second paid environment sampledState weight
    left right).trans ?_
  refine (actual left right).trans ?_
  refine (Circuit.referenceFiberSum_execute_retain (gates := AlgorithmGate.model)
    (oracles := DeclaredSource.model width (2 * width)) (operations := BitWord.model)
    (classicalOracles := .empty) (sampled ctx width).canonicalFreshKey (ParameterShape width)
    (sampled ctx width).canonicalFreshKey_fresh environment sampledState pull left right).trans ?_
  exact Circuit.referenceFiberSum_execute_retain (gates := AlgorithmGate.model)
    (oracles := DeclaredSource.model width (2 * width)) (operations := BitWord.model)
    (classicalOracles := .empty) ctx.canonicalFreshKey (Sampler.Capacity.SampleShape width)
    ctx.canonicalFreshKey_fresh environment state pullSecond left right

private lemma body_weight {N width : Nat} (bounds : RegisterBounds N width)
    (count : Nat) {ctx : RuntimeCtx .quantum}
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (refs : FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)
    (frame : FeedbackFrame modulus refs) {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    (seeded : BasisSeeded.Holds ctx.quantumLayout.zeroLabel state)
    (weight : Store (context ctx width count) → ℂ) :
    ∃ before : Store ctx → ℂ, ∀ left right : Reference.Index,
      ExecutionState.referenceFiberSum
        ((body count modulus refs wires).execute (CapacityQuery.environment bounds) Reference
          state) (fun entry _ => weight entry.1) left right =
        ExecutionState.referenceFiberSum state (fun entry _ => before entry.1) left right := by
  let environment := CapacityQuery.environment bounds
  induction count generalizing ctx History with
  | zero =>
      refine ⟨weight, fun left right => ?_⟩
      let identity := Circuit.id (allowAllocation := true) (model := CapacityQuery.model width) ctx
      change ExecutionState.referenceFiberSum (identity.execute environment Reference state)
        (fun entry _ => weight entry.1) left right = _
      have identityLaw := Circuit.execute_id (allowAllocation := true)
        (environment := environment) state
      rw [identityLaw, ExecutionState.referenceFiberSum_mapClassical]
  | succ count induction =>
      let first := attempt modulus refs wires
      let later := body count (nextInput modulus width) (nextFeedback refs) (nextWires wires)
      let advanced := first.execute environment Reference state
      obtain ⟨tailWeight, tailReference⟩ := induction (nextInput modulus width) (nextFeedback refs)
        (nextWires wires) (nextFeedback_frame modulus refs frame) advanced
        (attempt_restores_seed (environment := environment) modulus refs wires state) weight
      obtain ⟨before, firstReference⟩ := attempt_weight bounds modulus refs wires frame state
        seeded tailWeight
      refine ⟨before, fun left right => ?_⟩
      exact (Circuit.referenceFiberSum_execute_seq first later environment state weight left
        right).trans ((tailReference left right).trans (firstReference left right))

/-- The real loop and actual final pack pull the complete output Store weight back to the start. -/
lemma code_reference_pullback {N width : Nat} (bounds : RegisterBounds N width)
    (count : Nat) {ctx : RuntimeCtx .quantum}
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (refs : FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)
    (frame : FeedbackFrame modulus refs) {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    (seeded : BasisSeeded.Holds ctx.quantumLayout.zeroLabel state)
    (weight : Store (context ctx width count) → ℂ) :
    ∃ before : Store ctx → ℂ, ∀ left right : Reference.Index,
      ExecutionState.referenceFiberSum
        ((code modulus refs wires count).execute (CapacityQuery.environment bounds) Reference
          state) (fun entry _ => weight entry.1) left right =
        ExecutionState.referenceFiberSum state (fun entry _ => before entry.1) left right := by
  let environment := CapacityQuery.environment bounds
  let repeated := body count modulus refs wires
  let final := finalFeedback count refs
  let op := ClassicalOp.packOption (context ctx width count) (selectorInput final) final.result
  let pack := BitWord.instruction (execution := CapacityQuery.model width) op
  let entered := repeated.execute environment Reference state
  let pull := fun store : Store (context ctx width count) => weight (store.applyOp op)
  obtain ⟨before, bodyReference⟩ := body_weight bounds count modulus refs wires frame state
    seeded pull
  refine ⟨before, fun left right => ?_⟩
  refine (Circuit.referenceFiberSum_execute_seq repeated pack environment state weight
    left right).trans ?_
  change ExecutionState.referenceFiberSum
    ((BitWord.instruction (execution := CapacityQuery.model width) op).execute environment
      Reference entered) (fun entry _ => weight entry.1) left right = _
  rw [BitWord.bitWord_instruction_execute, ExecutionState.referenceFiberSum_mapClassical]
  exact bodyReference left right

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityLoop
