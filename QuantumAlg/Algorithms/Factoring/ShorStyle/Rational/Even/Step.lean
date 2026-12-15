/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.AllocationSupport
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Even.Transition
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Loop.Attempt
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Observation.Allocated

/-! # Actual even attempts reach the same chronological frame and eliminate empty output -/

namespace QuantumAlg.Factoring.ShorStyle.Rational

open Canonical Canonical.DeclaredSource.Runtime Execution ClassicalRoutines CapacityRound

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private lemma observation_allocate_input {ctx : RuntimeCtx .quantum} {width : Nat}
    (env : (CapacityQuery.model width).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    {shape : CShape} (input : CInputRef ctx shape) (property : shape.Value → Prop)
    (before : ∀ entry, 0 < (state.block entry).mass → property (entry.1.read input)) :
    let code := CapacityObservation.allocate ctx width
    ∀ entry, 0 < ((code.execute env Reference state).block entry).mass →
      property (entry.1.read (CapacityObservation.liftInput ctx width input)) := by
  let first := CapacityObservation.retainPhase ctx width
  let second := CapacityObservation.retainCells ctx width
  let middle := first.execute env Reference state
  let final := second.execute env Reference middle
  let lift := input.underRetained ctx.canonicalFreshKey (.bits (2 * width))
    ctx.canonicalFreshKey_fresh
  have middleRead := retain_supported_input env state ctx.canonicalFreshKey (.bits (2 * width))
    ctx.canonicalFreshKey_fresh input property before
  have finalRead := measurement_supported_input env middle 2 (2 * width) lift property middleRead
  dsimp only
  intro entry supported
  change 0 < (((first.seq second).execute env Reference state).block entry).mass at supported
  rw [Circuit.execute_seq] at supported
  exact State.supported_store_mapHistory final
    (fun history => (history.1, (history.2.1.1, (history.2.1.2, history.2.2))))
    (fun store => property (store.read (CapacityObservation.liftInput ctx width input)))
    finalRead entry supported

private lemma even_retained_step {ctx : RuntimeCtx .quantum} {N width : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : DeclaredSource.RegisterBounds N width) (even : Even N)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (refs : FeedbackRefs ctx width)
    (frame : FeedbackFrame modulus refs)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (CapacityLoop.parameterized ctx width) Reference
      ((CapacityQuery.model width).HiddenState × History))
    (normalized : state.IsNormalized)
    (admitted : CapacityLoop.Admitted declared (CapacityLoop.liftSampleRead modulus width)
      (CapacityLoop.feedbackAtSample refs) state) :
    let env := CapacityQuery.environment bounds
    let code := paidEven modulus refs
    let after := code.execute env Reference state
    CapacityLoop.StepResult declared (CapacityLoop.nextInput modulus width)
      (CapacityLoop.nextFeedback refs) after ((code.execute_mass env Reference state).trans
        normalized) (CapacityLoop.emptyMass (CapacityLoop.feedbackAtSample refs) state
          normalized) := by
  let env := CapacityQuery.environment bounds
  let sampled := CapacityLoop.parameterized ctx width
  let original := CapacityLoop.liftSampleRead modulus width
  let feedbackRefs := CapacityLoop.feedbackAtSample refs
  let parameter := FirstAccepted.cellRead (CapacityLoop.parameterCell ctx width)
  let allocation := CapacityObservation.allocate sampled width
  let loaded := allocation.execute env Reference state
  let actualModulus := CapacityLoop.nextInput modulus width
  let actualParameter := CapacityObservation.liftInput sampled width parameter
  let actualRefs := CapacityLoop.nextFeedback refs
  let recovery := actualEven actualModulus actualParameter feedbackRefs
  let latch := feedback feedbackRefs
  let completion := recovery.seq latch
  let completed := completion.execute env Reference loaded
  let code := allocation.seq completion
  let final := code.execute env Reference state
  let finalNorm := (code.execute_mass env Reference state).trans normalized
  have moduli : ∀ item, 0 < (loaded.block item).mass → (item.1.read actualModulus).toNat = N :=
    observation_allocate_input env state original (fun value => value.toNat = N)
      admitted.modulus_read
  have old : ∀ item, 0 < (loaded.block item).mass →
      SoundOrEmpty declared (CapacityLoop.selectorValue actualRefs item.1) := by
    intro item support
    change SoundOrEmpty declared (CShape.packOption
      (item.1.read (selectorInput (liftFeedback feedbackRefs))))
    rw [← liftInput_selectorInput feedbackRefs]
    exact observation_allocate_input env state (selectorInput feedbackRefs)
      (fun value => SoundOrEmpty declared (CShape.packOption value))
      admitted.selector_sound item support
  have zero := CapacityObservation.allocate_seeded sampled width env state admitted.seeded
  have ready : CapacityLoop.Admitted declared actualModulus actualRefs loaded :=
    ⟨moduli, old, zero⟩
  have geometry := CapacityLoop.nextFeedback_frame modulus refs frame
  have actual := even_feedback_complete declared bounds even actualModulus actualParameter
    feedbackRefs geometry loaded ready
  let retag (entry : (CapacityQuery.model width).HiddenState ×
      ((History × allocation.Path) × completion.Path)) :=
    (entry.1, (entry.2.1.1, (entry.2.1.2, entry.2.2)))
  have law : final = completed.mapHistory retag :=
    Circuit.execute_seq (environment := env) allocation completion state
  have inherited := CapacityLoop.admitted_mapHistory completed actual.1 retag
  have finalAdmission : CapacityLoop.Admitted declared actualModulus actualRefs final := by
    rw [law]
    exact inherited
  have present : ∀ item, 0 < (final.block item).mass →
      CapacityLoop.selectorValue actualRefs item.1 ≠ .optionNone := by
    intro item support
    rw [law] at support
    exact State.supported_store_mapHistory completed retag
      (fun store => CapacityLoop.selectorValue actualRefs store ≠ .optionNone)
      actual.2 item support
  exact ⟨finalAdmission, fun odd => False.elim (odd even),
    fun _ => CapacityLoop.emptyMass_zero_of_support actualRefs final finalNorm present⟩

/-- The paid even branch produces a sound actual output after one verification. -/
lemma evenAttempt_step {ctx : RuntimeCtx .quantum} {N width : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : DeclaredSource.RegisterBounds N width) (even : Even N)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (refs : FeedbackRefs ctx width)
    (frame : FeedbackFrame modulus refs)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    (normalized : state.IsNormalized)
    (admitted : CapacityLoop.Admitted declared modulus refs state) :
    let env := CapacityQuery.environment bounds
    let actual := evenAttempt modulus refs
    let after := actual.execute env Reference state
    CapacityLoop.StepResult declared (CapacityLoop.nextInput modulus width)
      (CapacityLoop.nextFeedback refs) after ((actual.execute_mass env Reference state).trans
        normalized) (CapacityLoop.emptyMass refs state normalized) := by
  let env := CapacityQuery.environment bounds
  let first := CapacityLoop.sampleAllocation ctx width
  let second := CapacityLoop.parameterAllocation ctx width
  let before := CapacityLoop.retainedState (width := width) env state
  let beforeNorm := CapacityLoop.retained_normalized (width := width) env state normalized
  let action := paidEven modulus refs
  have ready := CapacityLoop.retained_entry declared ctx modulus refs env state normalized admitted
  have paid := even_retained_step declared bounds even modulus refs frame before beforeNorm ready.1
  exact CapacityLoop.stepResult_of_actual_sequence declared (CapacityLoop.nextInput modulus width)
    (CapacityLoop.nextFeedback refs) first second action env state normalized ready.2 paid

end

end QuantumAlg.Factoring.ShorStyle.Rational
