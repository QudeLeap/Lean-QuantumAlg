/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Floor
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Preparation.Execution
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Preparation.Correctness
import all QuantumAlg.Core.Execution.Store.Ext

/-! # Actual stored-order floor preparation preserves the original typed records -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular ClassicalRoutines.FiniteCyclicDLP
open RawRecovery.Native

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

variable {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {sourceWidth width : Nat}

/-- The paid resize and seed use the same actual intermediate Store and native output paths. -/
private def loadedOrderStep (source : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : PreparationRefs ctx width) (store : Store ctx) :
    Store ctx × (floorOrderSeed (model := model) source refs).Path :=
  let resized := BitWord.instructionStep (execution := model)
    (ClassicalOp.wordResize sourceWidth (width + 1) ctx source refs.modulusWide) store
  let seeded := scaleSeedStep (model := model) refs.denominator resized.1
  (seeded.1, (resized.2, seeded.2))

/-- Paid order resizing and the single seed preserve the complete quantum-reference record. -/
private lemma floorOrderSeed_executes {environment : model.Environment}
    (source : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : PreparationRefs ctx width) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (floorOrderSeed (model := model) source refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := loadedOrderStep (model := model) source refs entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  refine (RawRecovery.Native.execute_preservingServiceSequence
    (BitWord.instruction (execution := model)
      (ClassicalOp.wordResize sourceWidth (width + 1) ctx source refs.modulusWide))
    (scaleSeed (model := model) refs.denominator)
    (BitWord.instructionStep (execution := model)
      (ClassicalOp.wordResize sourceWidth (width + 1) ctx source refs.modulusWide))
    (scaleSeedStep (model := model) refs.denominator)
    (fun _ {_} _ initial => BitWord.bitWord_instruction_execute
      (environment := environment) (execution := model)
      (ClassicalOp.wordResize sourceWidth (width + 1) ctx source refs.modulusWide) initial)
    (scaleSeed_execute (model := model) refs.denominator) Reference state).trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Only the actual wide-order and denominator destinations change in this prefix. -/
private lemma floorOrderSeed_read_other (source : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : PreparationRefs ctx width) {shape : CShape} (other : CInputRef ctx shape)
    (modulusFree : refs.modulusWide.key ∉ other.storageKeys)
    (denominatorFree : refs.denominator.key ∉ other.storageKeys) (store : Store ctx) :
    (loadedOrderStep (model := model) source refs store).1.read other = store.read other :=
  (scaleSeed_read_other (model := model) refs.denominator _ other denominatorFree).trans
    (Store.read_applyOp_of_not_mem_storageKeys store
      (ClassicalOp.wordResize sourceWidth (width + 1) ctx source refs.modulusWide)
      other modulusFree)

variable (source : CInputRef ctx (.unsignedWord sourceWidth))
    (sample : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (refs : PreparationRefs ctx width)

private def floorPreparationRecord (store : Store ctx) :
    Store ctx × (floorPreparation (model := model) source sample refs).Path :=
  let decoded := preparationDecodeStep (model := model) sample refs store
  let loaded := loadedOrderStep source refs decoded.1
  let scaled := preparationScaleStep (model := model) refs loaded.1
  let final := preparationFinalizeStep (model := model) refs scaled.1
  (final.1, ((decoded.2, loaded.2), (scaled.2, final.2)))

/-- The actual decode, stored-order load, floor divisions and final sign have one record. -/
lemma floorPreparation_executes (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (floorPreparation (model := model) source sample refs).execute environment Reference state =
      state.mapClassical (fun row =>
        let next := floorPreparationRecord (model := model) source sample refs row.1
        (next.1, (row.2.1, (row.2.2, next.2)))) := by
  let decode := preparationDecode (model := model) sample refs
  let constants := floorOrderSeed (model := model) source refs
  let scale := preparationScale (model := model) refs
  let finish := preparationFinalize (model := model) refs
  have seed := execute_preservingServiceSequence (environment := environment) decode constants
    (preparationDecodeStep (model := model) sample refs) (loadedOrderStep source refs)
    (preparationDecode_execute (model := model) sample refs)
    (floorOrderSeed_executes (model := model) source refs)
  have normalize := execute_preservingServiceSequence (environment := environment) scale finish
    (preparationScaleStep (model := model) refs) (preparationFinalizeStep (model := model) refs)
    (preparationScale_execute (model := model) refs)
    (preparationFinalize_execute (model := model) refs)
  let decodeRecord := fun store =>
    let decoded := preparationDecodeStep (model := model) sample refs store
    let loaded := loadedOrderStep source refs decoded.1
    (loaded.1, (decoded.2, loaded.2))
  let floorRecord := fun store =>
    let scaled := preparationScaleStep (model := model) refs store
    let ended := preparationFinalizeStep (model := model) refs scaled.1
    (ended.1, (scaled.2, ended.2))
  unfold floorPreparation
  have exactRecord := execute_preservingServiceSequence (environment := environment)
    (decode.seq constants) (scale.seq finish) decodeRecord floorRecord
    (fun Ref {_} _ before => (seed Ref before).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl))
    (fun Ref {_} _ before => (normalize Ref before).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl))
    Reference state
  refine exactRecord.trans ?_
  apply ExecutionState.executionState_mapClassical_congr
  funext row
  rfl

/-- Only the original thirteen lexical keys can be written in the native floor preparation. -/
lemma floorPreparation_read_other {shape : CShape} (other : CInputRef ctx shape)
    (free : ∀ index : Fin 13, refs.key index ∉ other.storageKeys) (store : Store ctx) :
    (floorPreparationRecord (model := model) source sample refs store).1.read other =
      store.read other :=
  (preparationFinalize_read_other (model := model) refs other (free 9) (free 12) (free 11) _).trans
    ((preparationScale_read_other (model := model) refs other (free 5) (free 6) (free 7) (free 8)
      _).trans ((floorOrderSeed_read_other (model := model)
      source refs other (free 3) (free 4) _).trans
      (preparationDecode_read_other (model := model) sample refs other
        (free 0) (free 1) (free 2) store)))

private lemma word_eq_of_natural {bits : Nat} (left right : CShape.Value (.unsignedWord bits))
    (same : left.toNat = right.toNat) : left = right := by
  cases left with
  | unsignedWord left =>
    cases right with
    | unsignedWord right =>
      exact congrArg CShape.Value.unsignedWord (Fin.ext same)

private lemma floorLoadedStore (spec : ModulusSpec width) (store : Store ctx)
    (order : (store.read source).toNat = spec.modulus) :
    (loadedOrderStep (model := model) source refs store).1 =
      (preparationConstantsStep (model := model) spec refs store).1 := by
  let resize := ClassicalOp.wordResize sourceWidth (width + 1) ctx source refs.modulusWide
  let literal := (ClassicalRoutines.ConstantWord.foldStep (model := model) refs.modulusWide
    (List.ofFn (ClassicalRoutines.ConstantWord.constantBits (width + 1) spec.modulus)) store).1
  have observed := ClassicalRoutines.ConstantWord.constantWord_read (model := model)
    refs.modulusWide spec.modulus store
  have wrote : literal.read (.storage refs.modulusWide.toCStorageRef) =
      CShape.wordResize (width + 1) (store.read source) := by
    apply word_eq_of_natural
    exact observed.trans (congrArg (fun n => n % 2 ^ (width + 1)) order.symm)
  have exactLiteral := Store.store_eq_write_of_read_frame store literal refs.modulusWide
    (CShape.wordResize (width + 1) (store.read source)) wrote (by
      intro shape other different
      apply ClassicalRoutines.ConstantWord.constantWord_fold_read_other
      simpa only [CInputRef.storageKeys, List.mem_singleton] using different)
  change (scaleSeedStep (model := model) refs.denominator (store.applyOp resize)).1 =
    (scaleSeedStep (model := model) refs.denominator literal).1
  exact congrArg (fun after => (scaleSeedStep (model := model) refs.denominator after).1)
    exactLiteral.symm

/-- The paid resize has the same real Store as the original loader on a supported input. -/
lemma floorPreparation_original_values (spec : ModulusSpec width) (refsDistinct : refs.Separated)
    (store : Store ctx) (outside : ∀ index : Fin 13, refs.key index ∉ source.storageKeys)
    (order : (store.read source).toNat = spec.modulus)
    (denominatorZero : (store.read (scaleRead refs.denominator)).toNat = 0)
    (zero : (store.read (scaleRead refs.zero)).toNat = 0) :
    let original := RawRecovery.normalize spec (preparationInput (store.read sample))
    let final := (floorPreparationRecord (model := model) source sample refs store).1
    (final.read (scaleRead refs.modulusWide)).toNat = spec.modulus ∧
      (final.read (scaleRead refs.left)).toNat = original.left.val ∧
      (final.read (scaleRead refs.negatedRight)).toNat =
        (RawRecovery.negateRight spec original).val := by
  let decode := (preparationDecodeStep (model := model) sample refs store).1
  have remained : (decode.read source).toNat = spec.modulus :=
    (congrArg CShape.Value.toNat (preparationDecode_read_other (model := model)
      sample refs source (outside 0) (outside 1) (outside 2) store)).trans order
  have exactLoad := floorLoadedStore (model := model) source refs spec decode remained
  have final : (floorPreparationRecord (model := model) source sample refs store).1 =
      (preparationStep (model := model) spec sample refs store).1 :=
    congrArg (fun loaded => (preparationFinalizeStep (model := model) refs
      (preparationScaleStep (model := model) refs loaded).1).1) exactLoad
  dsimp only
  rw [final]
  exact preparationBody_original_values (model := model) spec sample refs refsDistinct store
    denominatorZero zero

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
