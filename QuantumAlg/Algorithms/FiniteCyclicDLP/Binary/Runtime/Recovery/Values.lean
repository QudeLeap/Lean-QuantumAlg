/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Checks
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Recovery.Native.Attempt.Values

/-! # The actual borrowed-order attempt returns exactly its original checked candidate -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalAlgorithms.Modular ClassicalRoutines.FiniteCyclicDLP
open OrderRecovery.Native

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

universe u

variable {G : Type u} [Group G] [Fintype G] (source : KnownOrderProblem G)
    {ctx : RuntimeCtx .quantum}

local notation "geom" => Geometry.ofProblem source
local notation "m" => Geometry.model geom G
local notation "n" => Binary.groupWidth source
local notation "t" => OrderPreparation.width source

/-- On the actual supplied values, the two native output fields are the legacy attempt's fields. -/
lemma recoverSampleChecks_original
    (spec : ModulusSpec t) (modulus : spec.modulus = source.order)
    (inputs : Inputs geom G ctx) (sample : CInputRef ctx (.fixedVector (t + t) (.finite 2)))
    (refs : AttemptRefs ctx t) (distinct : (attemptKeys refs).Nodup)
    (outside : ∀ key ∈ attemptKeys refs,
      key ∉ inputs.generator.storageKeys ∧ key ∉ inputs.target.storageKeys)
    (quantum : (geom).oracleModel.Interpretation) :
    ∃ record : Store ctx × (m).HiddenState → (Store ctx × (m).HiddenState) ×
        (recoverSampleChecks inputs sample refs).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference ((m).HiddenState × History)),
        (recoverSampleChecks inputs sample refs).execute (recoveryEnvironmentAt quantum)
          Reference state = state.mapClassical (fun row =>
            let result := record (row.1, row.2.1)
            (result.1.1, (result.1.2, (row.2.2, result.2))))) ∧
      ∀ before : Store ctx × (m).HiddenState,
        (∀ {shape : CShape} (read : CInputRef ctx shape),
          (∀ key ∈ attemptKeys refs, key ∉ read.storageKeys) →
          (record before).1.1.read read = before.1.read read) ∧
        (inputs.Matches before.1 source →
          (record before).1.1.read (attemptCandidateRef refs) =
            attemptCandidateValue spec (before.1.read sample) ∧
          (record before).1.1.read (attemptFlagRef refs) =
            .bit (attemptAcceptedValue source spec (before.1.read sample))) := by
  obtain ⟨record, actual, observed⟩ :=
    recoverSampleChecks_record inputs sample refs spec quantum
  refine ⟨record, actual, ?_⟩
  intro before
  obtain ⟨raw, checked, keep, rawStore, groupStore, finish⟩ := observed before
  refine ⟨keep, ?_⟩
  intro given
  let data := RawRecovery.outputCells spec (RawRecovery.Native.preparationInput
    (before.1.read sample))
  have rawFrame := rawStore (given.order_eq.trans modulus.symm)
  have rawFields :
      raw.1.read (.storage refs.inverseSuccess.toCStorageRef) = data.first ∧
      raw.1.read (attemptCandidateRef refs) = data.second.first ∧
      raw.1.read (.storage refs.reconstruction.toCStorageRef) = data.second.second := by
    rw [rawFrame]
    exact raw_reads refs distinct before.1 data
  have outerKeys {shape : CShape} (read : CInputRef ctx shape)
      (free : ∀ key ∈ attemptKeys refs, key ∉ read.storageKeys) :
      raw.1.read read = before.1.read read := by
    rw [rawFrame]
    exact RawRecovery.Native.exposureWrite_read_other refs.inverseSuccess refs.candidate
      refs.reconstruction before.1 data read
      (free _ (by simp [attemptKeys])) (free _ (by simp [attemptKeys]))
      (free _ (by simp [attemptKeys]))
  have base := (outerKeys inputs.generator (fun key present => (outside key present).1)).trans
    given.generator_eq
  have target := (outerKeys inputs.target (fun key present => (outside key present).2)).trans
    given.target_eq
  have differentCandidate : refs.powerEqualsTarget.key ≠ refs.candidate.key := by
    intro same
    simp [attemptKeys, same] at distinct
  have differentInverse : refs.powerEqualsTarget.key ≠ refs.inverseSuccess.key := by
    intro same
    simp [attemptKeys, same] at distinct
  have differentReconstruction : refs.powerEqualsTarget.key ≠ refs.reconstruction.key := by
    intro same
    simp [attemptKeys, same] at distinct
  have checkedField := groupCheck_value (gates := AlgorithmGate.Ratio.model 1 (n + 1))
    (oracles := (geom).oracleModel) inputs.generator refs.powerEqualsTarget
    (attemptCandidateRef refs) inputs.target raw source.generator source.target base target
    (outside _ (by simp [attemptKeys])).1
    (by simpa [attemptCandidateRef, CInputRef.storageKeys] using differentCandidate)
    (outside _ (by simp [attemptKeys])).2
  have checkedKeep {shape : CShape} (read : CInputRef ctx shape)
      (apart : refs.powerEqualsTarget.key ∉ read.storageKeys) :
      checked.1.read read = raw.1.read read := by
    rw [groupStore]
    exact groupCheck_keeps_read (gates := AlgorithmGate.Ratio.model 1 (n + 1))
      (oracles := (geom).oracleModel) inputs.generator refs.powerEqualsTarget
      (attemptCandidateRef refs) inputs.target raw read apart
  have keptCandidate := checkedKeep (attemptCandidateRef refs)
    (by simpa [attemptCandidateRef, CInputRef.storageKeys] using differentCandidate)
  have keptInverse := checkedKeep (.storage refs.inverseSuccess.toCStorageRef)
    (by simpa [CInputRef.storageKeys] using differentInverse)
  have keptReconstruction := checkedKeep (.storage refs.reconstruction.toCStorageRef)
    (by simpa [CInputRef.storageKeys] using differentReconstruction)
  have rawCandidate : raw.1.read (attemptCandidateRef refs) = data.second.first :=
    rawFields.2.1
  have exactGroup : checked.1.read (.storage refs.powerEqualsTarget.toCStorageRef) =
      .bit (decide (source.generator ^ data.second.first.toNat = source.target)) := by
    rw [groupStore]
    exact checkedField.trans (congrArg (fun value : CShape.Word t =>
      CShape.Value.bit (decide (source.generator ^ value.toNat = source.target))) rawCandidate)
  let middle := checked.1.applyOp (rawAcceptanceOp refs)
  have rawWrite := raw_store refs checked.1
  have acceptedWrite := accepted_store refs middle
  have storeFinal := finish.trans acceptedWrite
  rw [storeFinal]
  change middle = _ at rawWrite
  rw [rawWrite]
  constructor
  · have acceptedApart : refs.acceptedCandidate.key ≠ refs.candidate.key := by
      intro same
      simp [attemptKeys, same] at distinct
    have rawApart : refs.rawAccepted.key ≠ refs.candidate.key := by
      intro same
      simp [attemptKeys, same] at distinct
    unfold attemptCandidateRef at *
    rw [Store.read_write_other _ _ _ _ acceptedApart, Store.read_write_other _ _ _ _ rawApart,
      keptCandidate]
    exact rawCandidate
  · have powerApart : refs.rawAccepted.key ≠ refs.powerEqualsTarget.key := by
      intro same
      simp [attemptKeys, same] at distinct
    unfold attemptFlagRef
    rw [Store.read_write_same, Store.read_write_same,
      Store.read_write_other _ _ _ _ powerApart, keptInverse, keptReconstruction, exactGroup,
      rawFields.1, rawFields.2.2]
    rfl

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
