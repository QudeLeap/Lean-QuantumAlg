/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Even.Transition
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Even.Record
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.Reference
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Observation.Allocated
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round.Transition
import all QuantumAlg.Core.Execution.Measurement.Cells.Store.Observation
import all QuantumAlg.Core.Execution.Reference.Observation

/-! # The actual fixed even attempt transports each complete Reference fiber -/

namespace QuantumAlg.Factoring.ShorStyle.Rational

open Canonical Canonical.DeclaredSource.Runtime Execution ClassicalRoutines
open CapacityRound CapacityMachine

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private lemma measurementCells_pullsBack {width : Nat} (ctx : RuntimeCtx .quantum)
    (env : (CapacityQuery.model width).Environment) (count : Nat) :
    PullsBack (MeasurementCells.allocate (model := CapacityQuery.model width) ctx 2 count) env :=
  fun weight =>
    ⟨fun store => weight (MeasurementCells.pushStore 2 count store),
      fun state left right =>
        MeasurementCells.allocate_referenceFiberSum_store env ctx 2 count state weight left right⟩

private lemma observation_pullsBack {width : Nat} (ctx : RuntimeCtx .quantum)
    (env : (CapacityQuery.model width).Environment) :
    PullsBack (CapacityObservation.allocate ctx width) env := by
  let first := CapacityObservation.retainPhase ctx width
  let last := CapacityObservation.retainCells ctx width
  have phase : PullsBack first env :=
    retain_pullsBack env ctx.canonicalFreshKey (.bits (2 * width)) ctx.canonicalFreshKey_fresh
  have cells : PullsBack last env :=
    measurementCells_pullsBack (CapacityObservation.packedContext ctx width) env (2 * width)
  exact seq_pullsBack phase cells

private lemma fixedEven_pullsBack {ctx : RuntimeCtx .quantum} {N width : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : DeclaredSource.RegisterBounds N width) (even : Even N)
    (modulus : CInputRef (CapacityObservation.post ctx width) (.unsignedWord (width + 1)))
    (parameter : CInputRef (CapacityObservation.post ctx width) (ParameterShape width))
    (refs : FeedbackRefs ctx width) :
    PullsBack ((actualEven modulus parameter refs).seq (feedback refs))
      (CapacityQuery.environment bounds) := by
  let env := CapacityQuery.environment bounds
  let output := (liftFeedback refs).result
  obtain ⟨record, law, _⟩ := evenRecover_record declared bounds even modulus parameter
    (FirstAccepted.cellRead (CapacityObservation.phaseRef ctx width)) output
  have recovered : PullsBack (actualEven modulus parameter refs) env := by
    intro weight
    refine ⟨fun store => weight (record store).1, ?_⟩
    intro Reference History _ state left right
    rw [law Reference state, ExecutionState.referenceFiberSum_mapClassical]
  have latched : PullsBack (feedback refs) env := by
    intro weight
    refine ⟨fun store => weight (feedbackRecord refs store).1, ?_⟩
    intro Reference History _ state left right
    have actual := FirstAccepted.Direct.Optional.into_execute
      (model := CapacityQuery.model width) (environment := env)
      (FirstAccepted.cellRead output) (liftFeedback refs).selector Reference state
    change ExecutionState.referenceFiberSum
      ((feedback refs).execute env Reference state) _ _ _ = _
    rw [show (feedback refs).execute env Reference state = _ from actual]
    exact ExecutionState.referenceFiberSum_mapClassical state _ _ left right
  exact seq_pullsBack recovered latched

private lemma evenAttempt_pullsBack {ctx : RuntimeCtx .quantum} {N width : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : DeclaredSource.RegisterBounds N width) (even : Even N)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (refs : FeedbackRefs ctx width) :
    PullsBack (evenAttempt modulus refs) (CapacityQuery.environment bounds) := by
  let env := CapacityQuery.environment bounds
  let sampled := CapacityLoop.sampled ctx width
  let entered := CapacityLoop.parameterized ctx width
  let first := CapacityLoop.sampleAllocation ctx width
  let second := CapacityLoop.parameterAllocation ctx width
  let newModulus := CapacityLoop.nextInput modulus width
  let newParameter := CapacityObservation.liftInput entered width
    (FirstAccepted.cellRead (CapacityLoop.parameterCell ctx width))
  have firstLaw : PullsBack first env :=
    retain_pullsBack env ctx.canonicalFreshKey (Sampler.Capacity.SampleShape width)
      ctx.canonicalFreshKey_fresh
  have secondLaw : PullsBack second env :=
    retain_pullsBack env sampled.canonicalFreshKey (ParameterShape width)
      sampled.canonicalFreshKey_fresh
  have physical := fixedEven_pullsBack declared bounds even newModulus newParameter
    (CapacityLoop.feedbackAtSample refs)
  exact seq_pullsBack firstLaw (seq_pullsBack secondLaw
    (seq_pullsBack (observation_pullsBack entered env) physical))

end

end QuantumAlg.Factoring.ShorStyle.Rational
