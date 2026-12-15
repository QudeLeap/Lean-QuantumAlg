/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Feedback
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Observation.Space
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery.Space
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Space
import all QuantumAlg.Primitives.ZReset.Bank.Parallel.Resources
import all QuantumAlg.Core.Execution.Trace.Composition

/-! # Live storage of one completed capacity Shor round and its real feedback -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound

open Execution ClassicalWorkspace

noncomputable section

/-- Fourteen recovery fields and the largest actually called native workspace. -/
def scratchSpace (width : Nat) : SpacePool .quantum :=
  SpacePool.ofShape (.bits (45 * width + 29))

private lemma scratch_eq (width : Nat) :
    ((fields width).map SpacePool.ofShape).sum +
      CapacityRecovery.scratch .quantum width = scratchSpace width := by
  apply SpacePool.ext
  intro axis
  cases axis <;> simp [fields, SpacePool.ofShape, CShape.bitWidth,
    CapacityRecovery.scratch, scratchSpace]
  omega

private lemma sampler_le_round (width : Nat) :
    Sampler.Capacity.additionalSpace .quantum width ≤ scratchSpace width := by
  intro axis
  cases axis <;>
    simp [Sampler.Capacity.additionalSpace, scratchSpace, SpacePool.ofShape, CShape.bitWidth]
  omega

variable {ctx : RuntimeCtx .quantum} {width : Nat}
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CWriteRef ctx (Sampler.Capacity.SampleShape width))
    (parameter : CWriteRef ctx (ParameterShape width))
    (output : CWriteRef ctx (.option (.unsignedWord width)))
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)

include wires in
private lemma reset_count :
    (CapacityObservation.post ctx width).systemCount = 2 * width + width := by
  have same := congrArg List.length (CapacityObservation.post_layout_wires ctx width wires)
  simpa only [QuantumLayout.wires_length] using same.symm

private lemma reset_cells
    (count : (CapacityObservation.post ctx width).systemCount = 2 * width + width) :
    (CapacityObservation.post ctx width).systemCount • SpacePool.ofShape (.finite 2) ≤
      scratchSpace width := by
  rw [count]
  intro axis
  cases axis <;> simp [scratchSpace, SpacePool.ofShape, CShape.bitWidth,
    show Nat.clog 2 2 = 1 by decide]
  omega

private lemma recover_resident
    (retained : CInputRef ctx (ParameterShape width)) (phase : CInputRef ctx (.bits (2 * width)))
    (path : (recover modulus retained phase output).Path) :
    (recover modulus retained phase output).peakResidentSpace path ≤
      ctx.residentSpace + scratchSpace width := by
  rw [add_comm ctx.residentSpace (scratchSpace width), ← scratch_eq]
  apply withCellsFrom_resident_le (model := CapacityQuery.model width)
    (Transport.id ctx) (fields width) (recoverBody modulus retained phase output)
  intro inner cells _ transport _ chosen
  rw [add_comm (CapacityRecovery.scratch .quantum width) inner.residentSpace]
  exact CapacityRecovery.code_resident_le (model := CapacityQuery.model width)
    (refs cells transport modulus retained phase output) chosen

/-- The real observe, recover, reset and feedback stages fit this postround resident allowance. -/
lemma attempt_resident_le (feedbackRefs : FeedbackRefs ctx width)
    (path : (attempt modulus sample parameter feedbackRefs wires).Path) :
    (attempt modulus sample parameter feedbackRefs wires).peakResidentSpace path ≤
      (CapacityObservation.post ctx width).residentSpace + scratchSpace width := by
  have observed := (CapacityObservation.code_resident_le modulus sample parameter wires
    path.1.1.1).trans (add_le_add le_rfl (sampler_le_round width))
  have recovered := recover_resident (CapacityObservation.liftInput ctx width modulus)
    (CapacityObservation.liftWrite ctx width feedbackRefs.result)
    (CapacityObservation.liftInput ctx width (.storage parameter.toCStorageRef))
    (.storage (CapacityObservation.phaseRef ctx width).toCStorageRef) path.1.1.2
  have resetPeak := ZReset.BankParallel.code_peakResidentSpace (services := .empty)
    (operations := BitWord.model) (oracles := DeclaredSource.model width (2 * width))
    (reset_qubits wires) path.1.2
  have resetBound := resetPeak.le.trans (add_le_add (reset_cells (reset_count wires)) le_rfl)
  have selected := ClassicalRoutines.FirstAccepted.Direct.Optional.into_resident_le
    (model := CapacityQuery.model width)
    (.storage (liftFeedback feedbackRefs).result.toCStorageRef)
    (liftFeedback feedbackRefs).selector path.2
  let observation := CapacityObservation.code ctx width wires modulus sample parameter
  let recovery := recover (CapacityObservation.liftInput ctx width modulus)
    (CapacityObservation.liftInput ctx width (.storage parameter.toCStorageRef))
    (.storage (CapacityObservation.phaseRef ctx width).toCStorageRef)
    (CapacityObservation.liftWrite ctx width feedbackRefs.result)
  let resetAll := reset wires
  let select := feedback feedbackRefs
  refine (Circuit.peakResidentSpace_seq ((observation.seq recovery).seq resetAll)
    select path).le.trans (SpacePool.max_le ?_
      (selected.trans (fun axis => Nat.le_add_right _ _)))
  refine (Circuit.peakResidentSpace_seq (observation.seq recovery) resetAll path.1).le.trans
    (SpacePool.max_le ?_ (resetBound.trans_eq (add_comm _ _)))
  exact (Circuit.peakResidentSpace_seq observation recovery path.1.1).le.trans
    (SpacePool.max_le observed recovered)

private lemma recover_auxiliary
    (retained : CInputRef ctx (ParameterShape width)) (phase : CInputRef ctx (.bits (2 * width)))
    (path : (recover modulus retained phase output).Path) :
    (recover modulus retained phase output).peakAuxiliarySpace path ≤
      ctx.auxiliarySpace + scratchSpace width := by
  rw [add_comm ctx.auxiliarySpace (scratchSpace width), ← scratch_eq]
  apply withCellsFrom_auxiliary_le (model := CapacityQuery.model width)
    (Transport.id ctx) (fields width) (recoverBody modulus retained phase output)
  intro inner cells _ transport _ chosen
  rw [add_comm (CapacityRecovery.scratch .quantum width) inner.auxiliarySpace]
  exact CapacityRecovery.code_auxiliary_le (model := CapacityQuery.model width)
    (refs cells transport modulus retained phase output) chosen

/-- The real observe, recover, reset and feedback stages fit this postround auxiliary allowance. -/
lemma attempt_auxiliary_le (feedbackRefs : FeedbackRefs ctx width)
    (path : (attempt modulus sample parameter feedbackRefs wires).Path) :
    (attempt modulus sample parameter feedbackRefs wires).peakAuxiliarySpace path ≤
      (CapacityObservation.post ctx width).auxiliarySpace + scratchSpace width := by
  have observed := (CapacityObservation.code_auxiliary_le modulus sample parameter wires
    path.1.1.1).trans (add_le_add le_rfl (sampler_le_round width))
  have recovered := recover_auxiliary (CapacityObservation.liftInput ctx width modulus)
    (CapacityObservation.liftWrite ctx width feedbackRefs.result)
    (CapacityObservation.liftInput ctx width (.storage parameter.toCStorageRef))
    (.storage (CapacityObservation.phaseRef ctx width).toCStorageRef) path.1.1.2
  have resetPeak := ZReset.BankParallel.code_peakAuxiliarySpace (services := .empty)
    (operations := BitWord.model) (oracles := DeclaredSource.model width (2 * width))
    (reset_qubits wires) path.1.2
  have resetBound := resetPeak.le.trans (add_le_add (reset_cells (reset_count wires)) le_rfl)
  have selected := ClassicalRoutines.FirstAccepted.Direct.Optional.into_auxiliary_le
    (model := CapacityQuery.model width)
    (.storage (liftFeedback feedbackRefs).result.toCStorageRef)
    (liftFeedback feedbackRefs).selector path.2
  let observation := CapacityObservation.code ctx width wires modulus sample parameter
  let recovery := recover (CapacityObservation.liftInput ctx width modulus)
    (CapacityObservation.liftInput ctx width (.storage parameter.toCStorageRef))
    (.storage (CapacityObservation.phaseRef ctx width).toCStorageRef)
    (CapacityObservation.liftWrite ctx width feedbackRefs.result)
  let resetAll := reset wires
  let select := feedback feedbackRefs
  refine (Circuit.peakAuxiliarySpace_seq ((observation.seq recovery).seq resetAll)
    select path).le.trans (SpacePool.max_le ?_
      (selected.trans (fun axis => Nat.le_add_right _ _)))
  refine (Circuit.peakAuxiliarySpace_seq (observation.seq recovery) resetAll path.1).le.trans
    (SpacePool.max_le ?_ (resetBound.trans_eq (add_comm _ _)))
  exact (Circuit.peakAuxiliarySpace_seq observation recovery path.1.1).le.trans
    (SpacePool.max_le observed recovered)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound
