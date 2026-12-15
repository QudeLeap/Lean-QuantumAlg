/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Floor.Preparation
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Floor.Checked
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Initialization.Restricted

/-! # The actual borrowed-order floor circuit returns the original decoder result -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular ClassicalRoutines.FiniteCyclicDLP
open RawRecovery.Native

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

variable {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {sourceWidth width : Nat}

/-- The native paid loader and original floor recovery yield the legacy semantic observation. -/
lemma floorIntoCells_actualRecord (spec : ModulusSpec width) (environment : model.Environment)
    (source : CInputRef ctx (.unsignedWord sourceWidth))
    (input : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit) :
    ∃ record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
        (floorIntoCells (model := model) source input inverseSuccess
          candidate reconstruction).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (floorIntoCells (model := model) source input inverseSuccess
          candidate reconstruction).execute environment Reference state =
            state.mapClassical (fun entry =>
              let result := record (entry.1, entry.2.1)
              (result.1.1, (result.1.2, (entry.2.2, result.2))))) ∧
      ∀ before : Store ctx × model.HiddenState,
        (∀ {shape : CShape} (other : CInputRef ctx shape),
          inverseSuccess.key ∉ other.storageKeys → candidate.key ∉ other.storageKeys →
          reconstruction.key ∉ other.storageKeys →
            (record before).1.1.read other = before.1.read other) ∧
        ((before.1.read source).toNat = spec.modulus →
          (record before).1.1 = exposureWrite inverseSuccess candidate reconstruction before.1
            (RawRecovery.outputCells spec (preparationInput (before.1.read input)))) := by
  let Post (before after : Store ctx) : Prop :=
    (∀ {shape : CShape} (other : CInputRef ctx shape),
      inverseSuccess.key ∉ other.storageKeys → candidate.key ∉ other.storageKeys →
      reconstruction.key ∉ other.storageKeys → after.read other = before.read other) ∧
    ((before.read source).toNat = spec.modulus →
      after = exposureWrite inverseSuccess candidate reconstruction before
        (RawRecovery.outputCells spec (preparationInput (before.read input))))
  unfold floorIntoCells
  apply withCells_actualRecord_initialized_restricted_post (environment := environment) _ _ _ Post
  intro inner cells distinct transport separated
  let refs := preparationRefs cells
  let order := transport.liftInput source
  let sample := transport.liftInput input
  let prefixCode := floorPreparation (model := model) order sample refs
  let suffixCode := floorCheckedExposure (model := model) refs
    (transport.liftWrite inverseSuccess) (transport.liftWrite candidate)
    (transport.liftWrite reconstruction)
  obtain ⟨tail, tailEquation, correct⟩ :=
    floorCheckedExposure_normalized_record (environment := environment)
      (model := model) spec refs (transport.liftWrite inverseSuccess)
      (transport.liftWrite candidate) (transport.liftWrite reconstruction)
  let prefixRecord (before : Store inner × model.HiddenState) :=
    let step := floorPreparationRecord (model := model) order sample refs before.1
    ((step.1, before.2), step.2)
  refine ⟨Circuit.sequenceRecord prefixCode suffixCode prefixRecord tail,
    Circuit.execute_sequenceRecord (environment := environment) prefixCode suffixCode
      prefixRecord tail (fun Reference {_} _ state =>
        (floorPreparation_executes (model := model) order sample refs environment
          Reference state).trans (ExecutionState.executionState_mapClassical_congr _ rfl))
      tailEquation, ?_⟩
  intro before initialized
  let original := transport.restrict before.1
  have entered : transport.ReadsAs original before.1 :=
    transport.workspaceTransport_restrict_readsAs before.1
  have preserved : transport.ReadsAs original (prefixRecord before).1.1 := by
    intro shape other
    exact (floorPreparation_read_other (model := model) order sample refs
      (transport.liftInput other)
      (fun index => preparationRefs_transport_avoids cells transport separated index other)
      before.1).trans (entered other)
  let final := (tail (prefixRecord before).1).1.1
  have returned : transport.ReadsAs (transport.restrict final) final :=
    transport.workspaceTransport_restrict_readsAs final
  constructor
  · intro shape other successFree candidateFree reconstructionFree
    have kept := (correct (prefixRecord before).1).1 (transport.liftInput other)
      (by simpa only [transport.liftWrite_key, transport.liftInput_storageKeys] using successFree)
      (by simpa only [transport.liftWrite_key, transport.liftInput_storageKeys] using candidateFree)
      (by simpa only [transport.liftWrite_key, transport.liftInput_storageKeys]
        using reconstructionFree)
    exact (returned other).symm.trans (kept.trans (preserved other))
  · intro paid
    have zero := preparationRefs_initialized_zero cells before.1 initialized
    have orderValue := (congrArg CShape.Value.toNat (entered source)).trans paid
    have values := floorPreparation_original_values (model := model) order sample refs spec
      (preparationRefs_separated cells distinct) before.1
      (fun index => preparationRefs_transport_avoids cells transport separated index source)
      orderValue zero.1 zero.2
    rw [entered input] at values
    let normalized := RawRecovery.normalize spec (preparationInput (original.read input))
    have written := (correct (prefixRecord before).1).2 normalized
      values.1 values.2.1 values.2.2
    have observed :
        RawRecovery.Nearest.outputCellsNormalized spec normalized =
          RawRecovery.outputCells spec (preparationInput (original.read input)) := rfl
    rw [observed] at written
    have finalReads : transport.ReadsAs
        (exposureWrite inverseSuccess candidate reconstruction original
          (RawRecovery.outputCells spec (preparationInput (original.read input))))
        (tail (prefixRecord before).1).1.1 := by
      rw [written]
      intro shape other
      exact exposureWrite_readsAs transport inverseSuccess candidate reconstruction original
        (prefixRecord before).1.1 preserved
        (RawRecovery.outputCells spec (preparationInput (original.read input))) other
    exact (transport.workspaceTransport_readsAs_restrict_iff).mp finalReads

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
