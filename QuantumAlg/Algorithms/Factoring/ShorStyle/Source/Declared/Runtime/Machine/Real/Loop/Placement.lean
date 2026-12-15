/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Loop
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round.Transition

/-!
# Actual chronological placement of the persistent cells

Every round adds fresh sample and parameter destinations. The original
modulus and all first-success registers retain their storage identities
through the two retained heads and all measured cells.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityLoop

open Execution ClassicalRoutines
open CapacityRound

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat}

private lemma sampled_input_keys {shape : CShape} (input : CInputRef ctx shape) :
    (liftSampleRead input width).storageKeys = input.storageKeys := by
  rw [liftSampleRead, CInputRef.storageKeys_underRetained, CInputRef.storageKeys_underRetained]

private lemma sampled_write_key {shape : CShape} (output : CWriteRef ctx shape) :
    (liftSampleWrite output width).key = output.key := rfl

private lemma sampled_selector (refs : FeedbackRefs ctx width) :
    liftSampleRead (selectorInput refs) width = selectorInput (feedbackAtSample refs) := rfl

private lemma sample_separate {shape : CShape} (input : CInputRef ctx shape) :
    (sampleCell ctx width).key ∉ (liftSampleRead input width).storageKeys := by
  rw [sampled_input_keys]
  exact fun conflict => ctx.canonicalFreshKey_fresh
    (CInputRef.storageKeys_subset_context input conflict)

private lemma parameter_separate {shape : CShape} (input : CInputRef ctx shape) :
    (parameterCell ctx width).key ∉ (liftSampleRead input width).storageKeys := by
  let first := input.underRetained ctx.canonicalFreshKey (Sampler.Capacity.SampleShape width)
    ctx.canonicalFreshKey_fresh
  rw [liftSampleRead, CInputRef.storageKeys_underRetained]
  exact fun conflict => (sampled ctx width).canonicalFreshKey_fresh
    (CInputRef.storageKeys_subset_context first conflict)

private lemma sample_parameter_separate :
    (parameterCell ctx width).key ∉ (FirstAccepted.cellRead (sampleCell ctx width)).storageKeys :=
  by
    let sample := CWriteRef.retainedHead ctx ctx.canonicalFreshKey
      (Sampler.Capacity.SampleShape width) ctx.canonicalFreshKey_fresh
    change (sampled ctx width).canonicalFreshKey ∉
      ((FirstAccepted.cellRead sample).underRetained (sampled ctx width).canonicalFreshKey
        (ParameterShape width) (sampled ctx width).canonicalFreshKey_fresh).storageKeys
    rw [CInputRef.storageKeys_underRetained]
    exact fun conflict => (sampled ctx width).canonicalFreshKey_fresh
      (CInputRef.storageKeys_subset_context (FirstAccepted.cellRead sample) conflict)

private lemma feedbackAtSample_frame
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (refs : FeedbackRefs ctx width)
    (frame : FeedbackFrame modulus refs) :
    FeedbackFrame (liftSampleRead modulus width) (feedbackAtSample refs) := by
  constructor
  · simpa only [feedbackAtSample, sampled_write_key, sampled_input_keys] using frame.resultModulus
  · rw [← sampled_selector, sampled_input_keys]
    simpa only [feedbackAtSample, sampled_write_key] using frame.resultSelector
  · simpa only [feedbackAtSample, sampled_write_key, sampled_input_keys] using
      frame.acceptedModulus
  · simpa only [feedbackAtSample, sampled_write_key, sampled_input_keys] using
      frame.selectedModulus
  · simpa only [feedbackAtSample, sampled_write_key, sampled_input_keys] using
      frame.unpackedModulus
  · exact ⟨by simpa only [feedbackAtSample, sampled_write_key] using
      frame.distinct.acceptedNeSelected,
      by simpa only [feedbackAtSample, sampled_write_key] using frame.distinct.acceptedNeUnpacked,
      by simpa only [feedbackAtSample, sampled_write_key] using frame.distinct.selectedNeUnpacked⟩

/-- Actual chronological allocation provides the placement needed by the next iteration. -/
lemma nextFeedback_frame (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : FeedbackRefs ctx width) (frame : FeedbackFrame modulus refs) :
    FeedbackFrame (nextInput modulus width) (nextFeedback refs) :=
  liftFeedback_frame _ _ (feedbackAtSample_frame modulus refs frame)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityLoop
