/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Composition.Uniqueness
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.Model.Bounds
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Nearest.StoredOrder.Acceptance
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reads.VerifierFrame

/-! # The stored candidate of an accepted raw recovery is the actual verified scalar -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.CandidateCheck.Native.Nearest

noncomputable section

open Execution ClassicalAlgorithms.Modular
open ClassicalRoutines.FiniteCyclicDLP.RawRecovery

attribute [local instance] Classical.decEq

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width capacity : Nat}

private lemma recoverAndVerifyStored_actualRecord_candidate
    (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (sample : CInputRef ctx (.fixedVector ((capacity + 4) + (capacity + 4)) (.finite 2)))
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord (capacity + 4)))
    (reconstruction : CWriteRef ctx .bit)
    (scalarResult : CWriteRef ctx (PointShape width)) (accepted : CWriteRef ctx .bit)
    (free : storedCheckFree input inverseSuccess candidate reconstruction scalarResult accepted) :
    let code := recoverAndVerifyStored (model := model) input sample inverseSuccess candidate
      reconstruction scalarResult accepted
    ∃ record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) × code.Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        code.execute environment Reference state = state.mapClassical (fun entry =>
          let result := record (entry.1, entry.2.1)
          (result.1.1, (result.1.2, (entry.2.2, result.2))))) ∧
      ∀ before : Store ctx × model.HiddenState,
        EllipticCurve.Input.valid witness (before.1.read input) →
        (record before).1.1.read (.storage candidate.toCStorageRef) =
          (FiniteCyclicDLP.RawRecovery.Nearest.outputCellsInput (storedRecoveryModulus witness)
            (Native.preparationInput (before.1.read sample))).second.first := by
  intro code
  obtain ⟨distinct, callerFree⟩ := free
  let spec := storedRecoveryModulus witness
  let order := EllipticCurve.Input.orderRef input
  let firstCode := FiniteCyclicDLP.RawRecovery.Nearest.storedSingleIntoCells (model := model)
    order sample inverseSuccess candidate reconstruction
  let secondCode := verifyStoredInto (model := model) input (.storage candidate.toCStorageRef)
    (.storage inverseSuccess.toCStorageRef) (.storage reconstruction.toCStorageRef)
    scalarResult accepted
  obtain ⟨decoded, decodeEquation, decodeCorrect⟩ :=
    FiniteCyclicDLP.RawRecovery.Nearest.storedSingleIntoCells_actualRecord
      (environment := environment) spec order sample inverseSuccess candidate reconstruction
  have freeRead {shape observed : CShape} (write : CWriteRef ctx shape)
      (source : CStorageRef ctx observed) (different : write.key ≠ source.key) :
      write.key ∉ (CInputRef.storage source).storageKeys := by
    simpa only [CInputRef.storageKeys, List.mem_singleton] using different
  let selected := CInputRef.storage candidate.toCStorageRef
  have candidateFree : scalarResult.key ∉ selected.storageKeys :=
    freeRead _ _ (by intro equality; simp [equality] at distinct)
  have acceptedFree : accepted.key ∉ selected.storageKeys :=
    freeRead _ _ (by intro equality; simp [equality] at distinct)
  obtain ⟨checked, checkEquation, kept⟩ :=
    verifier_retains_observed_read environment witness input selected
      (.storage inverseSuccess.toCStorageRef) (.storage reconstruction.toCStorageRef)
      scalarResult accepted selected (callerFree _ (by simp))
      candidateFree acceptedFree candidateFree
  refine ⟨Circuit.sequenceRecord firstCode secondCode decoded checked,
    Circuit.execute_sequenceRecord (environment := environment) firstCode secondCode decoded checked
      decodeEquation checkEquation, ?_⟩
  intro before valid
  have readOrder : (before.1.read order).toNat = spec.modulus :=
    EllipticCurve.Input.valid_order witness valid
  have supported : EllipticCurve.Input.valid witness ((decoded before).1.1.read input) := by
    rw [(decodeCorrect before).1 input (callerFree _ (by simp)) (callerFree _ (by simp))
      (callerFree _ (by simp))]
    exact valid
  let value := FiniteCyclicDLP.RawRecovery.Nearest.outputCellsInput spec
    (Native.preparationInput (before.1.read sample))
  have output := (decodeCorrect before).2 readOrder
  have reads := exposure_reads inverseSuccess candidate reconstruction before.1 value
    (by intro equality; simp [equality] at distinct)
    (by intro equality; simp [equality] at distinct)
    (by intro equality; simp [equality] at distinct)
  exact (kept (decoded before).1 supported).trans
    ((congrArg (fun store => store.read selected) output).trans reads.2.1)

/-- The candidate in the final store is canonical and satisfies the input point equation. -/
lemma recoverAndVerifyStored_actualRecord_sound
    (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (sample : CInputRef ctx (.fixedVector ((capacity + 4) + (capacity + 4)) (.finite 2)))
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord (capacity + 4)))
    (reconstruction : CWriteRef ctx .bit)
    (scalarResult : CWriteRef ctx (PointShape width)) (accepted : CWriteRef ctx .bit)
    (free : storedCheckFree input inverseSuccess candidate reconstruction scalarResult accepted) :
    let code := recoverAndVerifyStored (model := model) input sample inverseSuccess candidate
      reconstruction scalarResult accepted
    ∃ record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) × code.Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        code.execute environment Reference state = state.mapClassical (fun entry =>
          let result := record (entry.1, entry.2.1)
          (result.1.1, (result.1.2, (entry.2.2, result.2))))) ∧
      ∀ before : Store ctx × model.HiddenState,
        EllipticCurve.Input.valid witness (before.1.read input) →
        (((record before).1.1.read (.storage accepted.toCStorageRef)).toBool = true ↔
          SampleAccepted witness.curve (storedRecoveryModulus witness)
            witness.instanceData.basePoint.toMathlib witness.instanceData.targetPoint.toMathlib
            (before.1.read sample)) ∧
        (((record before).1.1.read (.storage accepted.toCStorageRef)).toBool = true →
          let value := ((record before).1.1.read (.storage candidate.toCStorageRef)).toNat
          value < witness.instanceData.subgroupOrder ∧
          value • witness.instanceData.basePoint.toMathlib =
            witness.instanceData.targetPoint.toMathlib) := by
  intro code
  obtain ⟨actual, execute, accepts⟩ := recoverAndVerifyStored_actualRecord
    (environment := environment) witness input sample inverseSuccess candidate reconstruction
    scalarResult accepted free
  obtain ⟨decoded, observe, value⟩ := recoverAndVerifyStored_actualRecord_candidate
    (environment := environment) witness input sample inverseSuccess candidate reconstruction
    scalarResult accepted free
  have same := Circuit.executionRecord_unique code environment actual decoded execute observe
  refine ⟨actual, execute, fun before valid => ⟨accepts before valid, ?_⟩⟩
  intro positive
  have equation := ((accepts before valid).mp positive).1
  rw [same, value before valid]
  exact ⟨FiniteCyclicDLP.RawRecovery.Nearest.outputCells_candidate_lt
    (storedRecoveryModulus witness) (Native.preparationInput (before.1.read sample)), equation⟩

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.CandidateCheck.Native.Nearest
