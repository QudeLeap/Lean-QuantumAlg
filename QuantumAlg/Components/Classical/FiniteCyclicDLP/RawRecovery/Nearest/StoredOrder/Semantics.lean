/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module

import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.StoredOrder.Correctness
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.StoredOrder.Exposure
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.Preparation.Placement.Semantics

/-! # Actual stored-order nearest recovery and its complete returned record -/

namespace QuantumAlg.ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Nearest

noncomputable section

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular RawRecovery.Native

attribute [local instance] Classical.decEq

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width orderWidth : Nat}

/-- The actual decoder, rounding, inverse and exposure all use one original order operand. -/
def storedSingleIntoCells (order : CInputRef ctx (.unsignedWord orderWidth))
    (sample : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit) : Circuit model ctx ctx :=
  withStoredPreparation (model := model) order sample fun refs transport =>
    withStoredCheckedExposure (model := model) refs (transport.liftWrite inverseSuccess)
      (transport.liftWrite candidate) (transport.liftWrite reconstruction)

/-- The genuine record computes exact nearest cells under the order read from its own input. -/
lemma storedSingleIntoCells_actualRecord (spec : ModulusSpec width)
    (order : CInputRef ctx (.unsignedWord orderWidth))
    (sample : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit) :
    let code := storedSingleIntoCells (model := model) order sample inverseSuccess candidate
      reconstruction
    ∃ record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) × code.Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        code.execute environment Reference state = state.mapClassical (fun entry =>
          let result := record (entry.1, entry.2.1)
          (result.1.1, (result.1.2, (entry.2.2, result.2))))) ∧
      ∀ before : Store ctx × model.HiddenState,
        (∀ {shape : CShape} (other : CInputRef ctx shape),
          inverseSuccess.key ∉ other.storageKeys → candidate.key ∉ other.storageKeys →
          reconstruction.key ∉ other.storageKeys →
            (record before).1.1.read other = before.1.read other) ∧
        ((before.1.read order).toNat = spec.modulus →
          (record before).1.1 = exposureWrite inverseSuccess candidate reconstruction before.1
            (outputCellsInput spec (preparationInput (before.1.read sample)))) := by
  let Post (before after : Store ctx) : Prop :=
    (∀ {shape : CShape} (other : CInputRef ctx shape),
      inverseSuccess.key ∉ other.storageKeys → candidate.key ∉ other.storageKeys →
      reconstruction.key ∉ other.storageKeys → after.read other = before.read other) ∧
      ((before.read order).toNat = spec.modulus →
        after = exposureWrite inverseSuccess candidate reconstruction before
          (outputCellsInput spec (preparationInput (before.read sample))))
  unfold storedSingleIntoCells withStoredPreparation
  apply withCells_actualRecord_initialized_post (environment := environment) _ _ _ Post
  intro inner cells distinct transport separated
  let refs := preparationRefs cells.tail
  let half := cells.head.ref
  let outerSuccess := transport.liftWrite inverseSuccess
  let outerCandidate := transport.liftWrite candidate
  let outerReconstruction := transport.liftWrite reconstruction
  have separatedTail : cells.tail.TransportSeparated transport := by
    cases cells with
    | cons _ _ => exact separated.2
  have free {shape : CShape} (other : CInputRef ctx shape) (index : Fin 13) :
      refs.key index ∉ (transport.liftInput other).storageKeys :=
    preparationRefs_transport_avoids cells.tail transport separatedTail index other
  have halfFree {shape : CShape} (other : CInputRef ctx shape) :
      half.key ∉ (transport.liftInput other).storageKeys := by
    cases cells with
    | cons _ _ => exact separated.1 other
  obtain ⟨checked, checkedEquation, checkedCorrect⟩ :=
    withStoredCheckedExposure_normalized_record (model := model) spec refs
      outerSuccess outerCandidate outerReconstruction
  let firstCode := storedPreparationBody (model := model) (transport.liftInput order)
    (transport.liftInput sample) refs half
  let secondCode := withStoredCheckedExposure (model := model) refs
    outerSuccess outerCandidate outerReconstruction
  let prepare := fun before : Store inner × model.HiddenState =>
    let result := storedPreparationStep (model := model) (transport.liftInput order)
      (transport.liftInput sample) refs half before.1
    ((result.1, before.2), result.2)
  refine ⟨Circuit.sequenceRecord firstCode secondCode prepare checked,
    Circuit.execute_sequenceRecord (environment := environment) firstCode secondCode prepare checked
      (fun reference {_} _ initial =>
        (storedPreparationBody_execute (model := model)
          (transport.liftInput order) (transport.liftInput sample) refs half reference
          initial).trans
          (ExecutionState.executionState_mapClassical_congr _ rfl)) checkedEquation, ?_⟩
  intro source before entered initialized
  let prepared := (prepare before).1
  let final := (checked prepared).1.1
  let target := transport.restrict final
  have preparedReads : transport.ReadsAs source prepared.1 := by
    intro shape other
    exact (storedPreparationBody_read_other (model := model) (transport.liftInput order)
      (transport.liftInput sample) refs half (transport.liftInput other)
      (free other) (halfFree other) before.1).trans (entered other)
  have finalReads : transport.ReadsAs target final :=
    transport.workspaceTransport_restrict_readsAs final
  refine ⟨target, ⟨?_, ?_⟩, finalReads⟩
  · intro shape other successFree candidateFree reconstructionFree
    have liftFree {shape' : CShape} (write : CWriteRef ctx shape')
        (outside : write.key ∉ other.storageKeys) :
        (transport.liftWrite write).key ∉ (transport.liftInput other).storageKeys := by
      rw [transport.liftWrite_key, transport.liftInput_storageKeys]
      exact outside
    exact (finalReads other).symm.trans (((checkedCorrect prepared).1
      (transport.liftInput other) (liftFree inverseSuccess successFree)
      (liftFree candidate candidateFree) (liftFree reconstruction reconstructionFree)).trans
      (preparedReads other))
  · intro orderValue
    have initTail : cells.tail.Initialized before.1 := by
      cases cells with
      | cons _ _ => exact initialized.2
    obtain ⟨denominatorZero, zeroValue⟩ :=
      preparationRefs_initialized_zero cells.tail before.1 initTail
    have loaded := (congrArg CShape.Value.toNat (entered order)).trans orderValue
    have values := storedPreparationBody_original_values (model := model) spec
      (transport.liftInput order) (transport.liftInput sample) refs half
      (preparationRefs_nearest_separation cells distinct) before.1 loaded
      (free order 0) (free order 1) (free order 2) denominatorZero zeroValue
    dsimp only at values
    rw [entered sample] at values
    have exactOutput := (checkedCorrect prepared).2
      (normalizeInput spec (preparationInput (source.read sample)))
      values.1 values.2.1 values.2.2
    have outputReads : transport.ReadsAs
        (exposureWrite inverseSuccess candidate reconstruction source
          (outputCellsInput spec (preparationInput (source.read sample)))) final := by
      change transport.ReadsAs _ (checked prepared).1.1
      rw [exactOutput]
      intro shape other
      exact exposureWrite_readsAs transport inverseSuccess candidate reconstruction source
        prepared.1 preparedReads (outputCellsInput spec (preparationInput (source.read sample)))
        other
    exact (transport.workspaceTransport_readsAs_restrict_iff).mp outputReads

end

end QuantumAlg.ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Nearest
