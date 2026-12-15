/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Even.Attempt
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Loop.Peak
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Observation.Space
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery.Space
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round.Space
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Space

/-! # The checked even child fits the same real retained frame and classical scratch -/

namespace QuantumAlg.Factoring.ShorStyle.Rational

open Canonical Canonical.DeclaredSource.Runtime Execution ClassicalRoutines ClassicalWorkspace

open CapacityLoop

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat}

private lemma evenRecovery_fits {model : ExecutionModel} [BitWord.Selected model]
    {inner : RuntimeCtx model.kind} (refs : CapacityRecovery.Refs inner width) :
    CapacityRecovery.Fits (.seq (CapacityRecovery.clear refs.zero)
      (.seq (ConstantWord.circuit refs.one 1) (CapacityRecovery.even refs)))
      (CapacityRecovery.scratch model.kind width) := by
  refine CapacityRecovery.Fits.seq (CapacityRecovery.instruction_fits _ _) ?_
  exact CapacityRecovery.Fits.seq (CapacityRecovery.constant_fits _ _ _)
    (CapacityRecovery.Fits.seq (CapacityRecovery.constant_fits _ _ _)
      (CapacityRecovery.verifyPackFits refs))

private lemma evenRecover_resident
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (parameter : CInputRef ctx (ParameterShape width)) (phase : CInputRef ctx (.bits (2 * width)))
    (output : CWriteRef ctx (.option (.unsignedWord width)))
    (path : (evenRecover modulus parameter phase output).Path) :
    (evenRecover modulus parameter phase output).peakResidentSpace path ≤
      ctx.residentSpace + CapacityRound.scratchSpace width := by
  rw [add_comm ctx.residentSpace (CapacityRound.scratchSpace width), ← CapacityRound.scratch_eq]
  apply withCellsFrom_resident_le (model := CapacityQuery.model width) (Transport.id ctx)
    (CapacityRound.fields width) (evenRecoveryBody modulus parameter phase output)
  intro inner cells _ transport _ selected
  rw [add_comm (CapacityRecovery.scratch .quantum width) inner.residentSpace]
  exact (evenRecovery_fits (model := CapacityQuery.model width)
    (CapacityRound.refs cells transport modulus parameter phase output) selected).1

private lemma paidEven_resident (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : CapacityRound.FeedbackRefs ctx width) (path : (paidEven modulus refs).Path) :
    (paidEven modulus refs).peakResidentSpace path ≤
      (CapacityLoop.next ctx width).residentSpace + CapacityRound.scratchSpace width := by
  let sampled := CapacityLoop.parameterized ctx width
  let input := CapacityLoop.liftSampleRead modulus width
  let refsAtSample := CapacityLoop.feedbackAtSample refs
  let parameter := CapacityLoop.parameterCell ctx width
  let placed := CapacityObservation.liftInput sampled width input
  let actualParameter := CapacityObservation.liftInput sampled width
    (.storage parameter.toCStorageRef)
  let phase := CInputRef.storage (CapacityObservation.phaseRef sampled width).toCStorageRef
  let result := CapacityObservation.liftWrite sampled width refsAtSample.result
  let allocation := CapacityObservation.allocate sampled width
  let recovery := evenRecover placed actualParameter phase result
  let feedback := CapacityRound.feedback refsAtSample
  have allocated := CapacityObservation.allocate_resident_le (ctx := sampled) (width := width)
    path.1
  have recovered := evenRecover_resident placed actualParameter phase result path.2.1
  have selected := FirstAccepted.Direct.Optional.into_resident_le
    (model := CapacityQuery.model width)
    (.storage (CapacityRound.liftFeedback refsAtSample).result.toCStorageRef)
    (CapacityRound.liftFeedback refsAtSample).selector path.2.2
  have wider : (CapacityLoop.next ctx width).residentSpace ≤
      (CapacityLoop.next ctx width).residentSpace + CapacityRound.scratchSpace width :=
    fun axis => Nat.le_add_right _ _
  refine (Circuit.peakResidentSpace_seq allocation (recovery.seq feedback) path).le.trans
    (SpacePool.max_le (allocated.trans wider) ?_)
  exact (Circuit.peakResidentSpace_seq recovery feedback path.2).le.trans
    (SpacePool.max_le recovered (selected.trans wider))

private lemma evenAttempt_resident
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : CapacityRound.FeedbackRefs ctx width) (path : (evenAttempt modulus refs).Path) :
    (evenAttempt modulus refs).peakResidentSpace path ≤
      (next ctx width).residentSpace + CapacityRound.scratchSpace width := by
  have sampled_le :
      (sampled ctx width).residentSpace ≤ (parameterized ctx width).residentSpace := by
    unfold parameterized
    rw [RuntimeCtx.residentSpace_addRetained]
    exact fun axis => Nat.le_add_left _ _
  have measured_le :
      (parameterized ctx width).residentSpace ≤ (next ctx width).residentSpace := by
    unfold next CapacityObservation.post CapacityObservation.packedContext
    rw [MeasurementCells.context_residentSpace, RuntimeCtx.residentSpace_addRetained]
    exact fun axis => (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)
  have final_le : (next ctx width).residentSpace ≤
      (next ctx width).residentSpace + CapacityRound.scratchSpace width :=
    fun axis => Nat.le_add_right _ _
  have paid := paidEven_resident modulus refs path.2.2
  let first := sampleAllocation ctx width
  let second := parameterAllocation ctx width
  let physical := paidEven modulus refs
  have samplePeak := Circuit.peakResidentSpace_retain (model := CapacityQuery.model width)
    ctx.canonicalFreshKey (Sampler.Capacity.SampleShape width) ctx.canonicalFreshKey_fresh path.1
  have parameterPeak := Circuit.peakResidentSpace_retain (model := CapacityQuery.model width)
    (sampled ctx width).canonicalFreshKey (ParameterShape width)
    (sampled ctx width).canonicalFreshKey_fresh path.2.1
  refine (Circuit.peakResidentSpace_seq first (second.seq physical) path).le.trans
    (SpacePool.max_le (samplePeak.le.trans (sampled_le.trans (measured_le.trans final_le))) ?_)
  exact (Circuit.peakResidentSpace_seq second physical path.2).le.trans
    (SpacePool.max_le (parameterPeak.le.trans (measured_le.trans final_le)) paid)

private lemma evenRecover_auxiliary
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (parameter : CInputRef ctx (ParameterShape width)) (phase : CInputRef ctx (.bits (2 * width)))
    (output : CWriteRef ctx (.option (.unsignedWord width)))
    (path : (evenRecover modulus parameter phase output).Path) :
    (evenRecover modulus parameter phase output).peakAuxiliarySpace path ≤
      ctx.auxiliarySpace + CapacityRound.scratchSpace width := by
  rw [add_comm ctx.auxiliarySpace (CapacityRound.scratchSpace width), ← CapacityRound.scratch_eq]
  apply withCellsFrom_auxiliary_le (model := CapacityQuery.model width) (Transport.id ctx)
    (CapacityRound.fields width) (evenRecoveryBody modulus parameter phase output)
  intro inner cells _ transport _ selected
  rw [add_comm (CapacityRecovery.scratch .quantum width) inner.auxiliarySpace]
  exact (evenRecovery_fits (model := CapacityQuery.model width)
    (CapacityRound.refs cells transport modulus parameter phase output) selected).2

private lemma paidEven_auxiliary (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : CapacityRound.FeedbackRefs ctx width) (path : (paidEven modulus refs).Path) :
    (paidEven modulus refs).peakAuxiliarySpace path ≤
      (CapacityLoop.next ctx width).auxiliarySpace + CapacityRound.scratchSpace width := by
  let sampled := CapacityLoop.parameterized ctx width
  let input := CapacityLoop.liftSampleRead modulus width
  let refsAtSample := CapacityLoop.feedbackAtSample refs
  let parameter := CapacityLoop.parameterCell ctx width
  let placed := CapacityObservation.liftInput sampled width input
  let actualParameter := CapacityObservation.liftInput sampled width
    (.storage parameter.toCStorageRef)
  let phase := CInputRef.storage (CapacityObservation.phaseRef sampled width).toCStorageRef
  let result := CapacityObservation.liftWrite sampled width refsAtSample.result
  let allocation := CapacityObservation.allocate sampled width
  let recovery := evenRecover placed actualParameter phase result
  let feedback := CapacityRound.feedback refsAtSample
  have allocated := CapacityObservation.allocate_auxiliary_le (ctx := sampled) (width := width)
    path.1
  have recovered := evenRecover_auxiliary placed actualParameter phase result path.2.1
  have selected := FirstAccepted.Direct.Optional.into_auxiliary_le
    (model := CapacityQuery.model width)
    (.storage (CapacityRound.liftFeedback refsAtSample).result.toCStorageRef)
    (CapacityRound.liftFeedback refsAtSample).selector path.2.2
  have wider : (CapacityLoop.next ctx width).auxiliarySpace ≤
      (CapacityLoop.next ctx width).auxiliarySpace + CapacityRound.scratchSpace width :=
    fun axis => Nat.le_add_right _ _
  refine (Circuit.peakAuxiliarySpace_seq allocation (recovery.seq feedback) path).le.trans
    (SpacePool.max_le (allocated.trans wider) ?_)
  exact (Circuit.peakAuxiliarySpace_seq recovery feedback path.2).le.trans
    (SpacePool.max_le recovered (selected.trans wider))

private lemma evenAttempt_auxiliary
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : CapacityRound.FeedbackRefs ctx width) (path : (evenAttempt modulus refs).Path) :
    (evenAttempt modulus refs).peakAuxiliarySpace path ≤
      (next ctx width).auxiliarySpace + CapacityRound.scratchSpace width := by
  have sampled_le :
      (sampled ctx width).auxiliarySpace ≤ (parameterized ctx width).auxiliarySpace := by
    unfold parameterized
    rw [RuntimeCtx.auxiliarySpace_addRetained]
    exact fun axis => Nat.le_add_left _ _
  have measured_le :
      (parameterized ctx width).auxiliarySpace ≤ (next ctx width).auxiliarySpace := by
    unfold next CapacityObservation.post CapacityObservation.packedContext
    rw [MeasurementCells.context_auxiliarySpace, RuntimeCtx.auxiliarySpace_addRetained]
    exact fun axis => (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)
  have final_le : (next ctx width).auxiliarySpace ≤
      (next ctx width).auxiliarySpace + CapacityRound.scratchSpace width :=
    fun axis => Nat.le_add_right _ _
  have paid := paidEven_auxiliary modulus refs path.2.2
  let first := sampleAllocation ctx width
  let second := parameterAllocation ctx width
  let physical := paidEven modulus refs
  have samplePeak := Circuit.peakAuxiliarySpace_retain (model := CapacityQuery.model width)
    ctx.canonicalFreshKey (Sampler.Capacity.SampleShape width) ctx.canonicalFreshKey_fresh path.1
  have parameterPeak := Circuit.peakAuxiliarySpace_retain (model := CapacityQuery.model width)
    (sampled ctx width).canonicalFreshKey (ParameterShape width)
    (sampled ctx width).canonicalFreshKey_fresh path.2.1
  refine (Circuit.peakAuxiliarySpace_seq first (second.seq physical) path).le.trans
    (SpacePool.max_le (samplePeak.le.trans (sampled_le.trans (measured_le.trans final_le))) ?_)
  exact (Circuit.peakAuxiliarySpace_seq second physical path.2).le.trans
    (SpacePool.max_le (parameterPeak.le.trans (measured_le.trans final_le)) paid)

end

end QuantumAlg.Factoring.ShorStyle.Rational
