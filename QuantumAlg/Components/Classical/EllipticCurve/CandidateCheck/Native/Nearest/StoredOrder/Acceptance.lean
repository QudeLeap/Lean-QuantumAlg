/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module

import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Nearest.StoredOrder
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Nearest.Recovery.Correctness
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Nearest.Persistent.Correctness

/-! # One actual record carries measured recovery and the runtime group check -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.CandidateCheck.Native.Nearest

noncomputable section

open Execution ClassicalAlgorithms.Modular
open ClassicalRoutines.FiniteCyclicDLP.RawRecovery

attribute [local instance] Classical.decEq

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width capacity : Nat}

private def storedRecoveryModulus (witness : EllipticCurve.Input.Witness width capacity) :
    ModulusSpec (capacity + 4) where
  modulus := witness.instanceData.subgroupOrder
  two_le := witness.instanceData.subgroupOrder_prime.two_le
  le_capacity := witness.order_le_capacity.trans (Nat.pow_le_pow_right (by decide) (by omega))

/-- Fresh paid destinations avoid both the original input and every other result cell. -/
private def storedCheckFree
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord (capacity + 4)))
    (reconstruction : CWriteRef ctx .bit)
    (scalarResult : CWriteRef ctx (PointShape width)) (accepted : CWriteRef ctx .bit) : Prop :=
  let destinations := [inverseSuccess.key, candidate.key, reconstruction.key, scalarResult.key,
    accepted.key]
  destinations.Nodup ∧ ∀ key ∈ destinations, key ∉ input.storageKeys

/-- The registered group check observes the candidate produced by the actual paid sample. -/
lemma recoverAndVerifyStored_actualRecord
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
            (before.1.read sample)) := by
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
  obtain ⟨checked, checkEquation, checkCorrect⟩ :=
    verifyStoredInto_actualRecord (environment := environment) witness input
      (.storage candidate.toCStorageRef) (.storage inverseSuccess.toCStorageRef)
      (.storage reconstruction.toCStorageRef) scalarResult accepted
      (callerFree scalarResult.key (by simp))
      (freeRead _ _ (by intro equality; simp [equality] at distinct))
      (freeRead _ _ (by intro equality; simp [equality] at distinct))
      (freeRead _ _ (by intro equality; simp [equality] at distinct))
      (freeRead _ _ (by intro equality; simp [equality] at distinct))
      (freeRead _ _ (by intro equality; simp [equality] at distinct))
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
  change ((checked (decoded before).1).1.1.read (.storage accepted.toCStorageRef)).toBool =
    true ↔ SampleAccepted witness.curve spec witness.instanceData.basePoint.toMathlib
      witness.instanceData.targetPoint.toMathlib (before.1.read sample)
  rw [checkCorrect (decoded before).1 supported, output, reads.1, reads.2.1, reads.2.2]
  rfl

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.CandidateCheck.Native.Nearest
