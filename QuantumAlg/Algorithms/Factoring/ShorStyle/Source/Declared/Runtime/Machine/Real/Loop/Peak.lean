/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Loop.Space
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round.Space
import all QuantumAlg.Core.Execution.Trace.Composition
import all QuantumAlg.Core.Execution.Measurement.Cells

/-! # Peak storage across the actual chronological Shor capacity rounds -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityLoop

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat}
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : CapacityRound.FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)

lemma context_resident_mono (ctx : RuntimeCtx .quantum) (width count : Nat) :
    ctx.residentSpace ≤ (context ctx width count).residentSpace := by
  rw [context_residentSpace]
  exact fun axis => Nat.le_add_left _ _

private lemma attempt_resident
    (path : (attempt modulus refs wires).Path) :
    (attempt modulus refs wires).peakResidentSpace path ≤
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
  have paid := CapacityRound.attempt_resident_le (liftSampleRead modulus width)
    (sampleCell ctx width) (parameterCell ctx width) (sampleWires wires)
    (feedbackAtSample refs) path.2.2
  let first := sampleAllocation ctx width
  let second := parameterAllocation ctx width
  let physical := paidAttempt modulus refs wires
  have samplePeak := Circuit.peakResidentSpace_retain (model := CapacityQuery.model width)
    ctx.canonicalFreshKey (Sampler.Capacity.SampleShape width) ctx.canonicalFreshKey_fresh path.1
  have parameterPeak := Circuit.peakResidentSpace_retain (model := CapacityQuery.model width)
    (sampled ctx width).canonicalFreshKey (ParameterShape width)
    (sampled ctx width).canonicalFreshKey_fresh path.2.1
  refine (Circuit.peakResidentSpace_seq first (second.seq physical) path).le.trans
    (SpacePool.max_le (samplePeak.le.trans (sampled_le.trans (measured_le.trans final_le))) ?_)
  exact (Circuit.peakResidentSpace_seq second physical path.2).le.trans
    (SpacePool.max_le (parameterPeak.le.trans (measured_le.trans final_le)) paid)

/-- Cumulative retained samples are charged simultaneously with the single active scratch frame. -/
lemma body_resident_le (count : Nat) (path : (body count modulus refs wires).Path) :
    (body count modulus refs wires).peakResidentSpace path ≤
      (context ctx width count).residentSpace + CapacityRound.scratchSpace width := by
  induction count generalizing ctx with
  | zero =>
      exact (Circuit.peakResidentSpace_id (model := CapacityQuery.model width) path).le.trans
        (fun axis => Nat.le_add_right _ _)
  | succ count induction =>
      let first := attempt modulus refs wires
      let remaining := body count (nextInput modulus width) (nextFeedback refs) (nextWires wires)
      have firstBound := (attempt_resident modulus refs wires path.1).trans
        (add_le_add (context_resident_mono (next ctx width) width count) le_rfl)
      have remainingBound := induction (nextInput modulus width) (nextFeedback refs)
        (nextWires wires) path.2
      exact (Circuit.peakResidentSpace_seq first remaining path).le.trans
        (SpacePool.max_le firstBound remainingBound)

/-- The terminal first-factor pack adds no new live storage. -/
lemma code_resident_le (count : Nat) (path : (code modulus refs wires count).Path) :
    (code modulus refs wires count).peakResidentSpace path ≤
      (context ctx width count).residentSpace + CapacityRound.scratchSpace width := by
  let retained := finalFeedback count refs
  let output := ClassicalOp.packOption (context ctx width count)
    (.product (.storage retained.selector.selection.accepted.toCStorageRef)
      (.storage retained.selector.selection.selected.toCStorageRef)) retained.result
  let tail := BitWord.instruction (execution := CapacityQuery.model width) output
  have packed := Circuit.peakResidentSpace_classical
    (BitWord.selectedApplication (execution := CapacityQuery.model width) output) path.2
  exact (Circuit.peakResidentSpace_seq (body count modulus refs wires) tail path).le.trans
    (SpacePool.max_le (body_resident_le modulus refs wires count path.1)
      (packed.le.trans (fun axis => Nat.le_add_right _ _)))

lemma context_auxiliary_mono (ctx : RuntimeCtx .quantum) (width count : Nat) :
    ctx.auxiliarySpace ≤ (context ctx width count).auxiliarySpace := by
  rw [context_auxiliarySpace]
  exact fun axis => Nat.le_add_left _ _

private lemma attempt_auxiliary
    (path : (attempt modulus refs wires).Path) :
    (attempt modulus refs wires).peakAuxiliarySpace path ≤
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
  have paid := CapacityRound.attempt_auxiliary_le (liftSampleRead modulus width)
    (sampleCell ctx width) (parameterCell ctx width) (sampleWires wires)
    (feedbackAtSample refs) path.2.2
  let first := sampleAllocation ctx width
  let second := parameterAllocation ctx width
  let physical := paidAttempt modulus refs wires
  have samplePeak := Circuit.peakAuxiliarySpace_retain (model := CapacityQuery.model width)
    ctx.canonicalFreshKey (Sampler.Capacity.SampleShape width) ctx.canonicalFreshKey_fresh path.1
  have parameterPeak := Circuit.peakAuxiliarySpace_retain (model := CapacityQuery.model width)
    (sampled ctx width).canonicalFreshKey (ParameterShape width)
    (sampled ctx width).canonicalFreshKey_fresh path.2.1
  refine (Circuit.peakAuxiliarySpace_seq first (second.seq physical) path).le.trans
    (SpacePool.max_le (samplePeak.le.trans (sampled_le.trans (measured_le.trans final_le))) ?_)
  exact (Circuit.peakAuxiliarySpace_seq second physical path.2).le.trans
    (SpacePool.max_le (parameterPeak.le.trans (measured_le.trans final_le)) paid)

/-- Cumulative retained samples are charged simultaneously with the single active scratch frame. -/
lemma body_auxiliary_le (count : Nat) (path : (body count modulus refs wires).Path) :
    (body count modulus refs wires).peakAuxiliarySpace path ≤
      (context ctx width count).auxiliarySpace + CapacityRound.scratchSpace width := by
  induction count generalizing ctx with
  | zero =>
      exact (Circuit.peakAuxiliarySpace_id (model := CapacityQuery.model width) path).le.trans
        (fun axis => Nat.le_add_right _ _)
  | succ count induction =>
      let first := attempt modulus refs wires
      let remaining := body count (nextInput modulus width) (nextFeedback refs) (nextWires wires)
      have firstBound := (attempt_auxiliary modulus refs wires path.1).trans
        (add_le_add (context_auxiliary_mono (next ctx width) width count) le_rfl)
      have remainingBound := induction (nextInput modulus width) (nextFeedback refs)
        (nextWires wires) path.2
      exact (Circuit.peakAuxiliarySpace_seq first remaining path).le.trans
        (SpacePool.max_le firstBound remainingBound)

/-- The terminal first-factor pack adds no new live storage. -/
lemma code_auxiliary_le (count : Nat) (path : (code modulus refs wires count).Path) :
    (code modulus refs wires count).peakAuxiliarySpace path ≤
      (context ctx width count).auxiliarySpace + CapacityRound.scratchSpace width := by
  let retained := finalFeedback count refs
  let output := ClassicalOp.packOption (context ctx width count)
    (.product (.storage retained.selector.selection.accepted.toCStorageRef)
      (.storage retained.selector.selection.selected.toCStorageRef)) retained.result
  let tail := BitWord.instruction (execution := CapacityQuery.model width) output
  have packed := Circuit.peakAuxiliarySpace_classical
    (BitWord.selectedApplication (execution := CapacityQuery.model width) output) path.2
  exact (Circuit.peakAuxiliarySpace_seq (body count modulus refs wires) tail path).le.trans
    (SpacePool.max_le (body_auxiliary_le modulus refs wires count path.1)
      (packed.le.trans (fun axis => Nat.le_add_right _ _)))

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityLoop
