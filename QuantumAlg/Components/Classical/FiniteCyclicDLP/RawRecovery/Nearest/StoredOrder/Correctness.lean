/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.StoredOrder.Preparation
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.Preparation.Correctness

/-! # Exact nearest values from the stored-order preparation -/

namespace QuantumAlg.ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Nearest

open Execution ClassicalAlgorithms.Modular RawRecovery.Native

noncomputable section

attribute [local instance] Classical.decEq

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {width orderWidth : Nat}

private lemma storedPreparationConstants_values (spec : ModulusSpec width)
    (order : CInputRef ctx (.unsignedWord orderWidth))
    (refs : PreparationRefs ctx width) (separate : refs.Separated) (store : Store ctx)
    (orderValue : (store.read order).toNat = spec.modulus)
    (initialZero : (store.read (scaleRead refs.denominator)).toNat = 0) :
    let final := (storedPreparationConstantsStep (model := model) order refs store).1
    (final.read (scaleRead refs.modulusWide)).toNat = spec.modulus ∧
      (final.read (scaleRead refs.denominator)).toNat = 2 ^ width := by
  let resized := store.applyOp (Word.PowerOfTwo.Scale.resizeOp order refs.modulusWide)
  have different : refs.modulusWide.key ≠ refs.denominator.key :=
    refs.key_ne separate 3 4 (by decide)
  have modulusFree : refs.denominator.key ∉ (scaleRead refs.modulusWide).storageKeys := by
    simpa only [scaleRead, CInputRef.storageKeys, List.mem_singleton] using different.symm
  have denominatorFree : refs.modulusWide.key ∉ (scaleRead refs.denominator).storageKeys := by
    simpa only [scaleRead, CInputRef.storageKeys, List.mem_singleton] using different
  have actualOrder : (resized.read (scaleRead refs.modulusWide)).toNat = spec.modulus := by
    have bounded : spec.modulus < 2 ^ (width + 1) := modulusSpec_modulus_lt_extended spec
    exact (Word.PowerOfTwo.Scale.resize_read order refs.modulusWide store).trans (by
      rw [orderValue, Nat.mod_eq_of_lt bounded])
  have denominator : resized.read (scaleRead refs.denominator) =
      store.read (scaleRead refs.denominator) := by
    dsimp only [resized, Store.applyOp, Word.PowerOfTwo.Scale.resizeOp, ClassicalOp.outputRef]
    exact Store.read_write_of_not_mem_storageKeys _ _ _ _ denominatorFree
  exact ⟨(congrArg CShape.Value.toNat
    (scaleSeed_read_other (model := model) refs.denominator resized
      (scaleRead refs.modulusWide) modulusFree)).trans actualOrder,
    scaleSeed_zero_value (model := model) refs.denominator resized
      ((congrArg CShape.Value.toNat denominator).trans initialZero)⟩

private lemma storedPreparationConstants_read_other
    (order : CInputRef ctx (.unsignedWord orderWidth))
    (refs : PreparationRefs ctx width) {shape : CShape} (other : CInputRef ctx shape)
    (modulusFree : refs.modulusWide.key ∉ other.storageKeys)
    (denominatorFree : refs.denominator.key ∉ other.storageKeys) (store : Store ctx) :
    (storedPreparationConstantsStep (model := model) order refs store).1.read other =
      store.read other := by
  refine (scaleSeed_read_other (model := model) refs.denominator _ other denominatorFree).trans ?_
  simp only [BitWord.instructionStep, Store.applyOp, Word.PowerOfTwo.Scale.resizeOp,
    ClassicalOp.outputRef]
  exact Store.read_write_of_not_mem_storageKeys _ _ _ _ modulusFree

/-- The complete actual pre-engine store contains exactly the original normalized inputs. -/
lemma storedPreparationBody_original_values {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (spec : ModulusSpec width)
    (order : CInputRef ctx (.unsignedWord orderWidth))
    (input : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (refs : PreparationRefs ctx width)
    (half : CWriteRef ctx (.unsignedWord (width + (width + 1))))
    (separate : PreparationSeparation refs half) (store : Store ctx)
    (orderValue : (store.read order).toNat = spec.modulus)
    (decodedFree : refs.key 0 ∉ order.storageKeys)
    (leftFree : refs.key 1 ∉ order.storageKeys)
    (rightFree : refs.key 2 ∉ order.storageKeys)
    (denominatorZero : (store.read (scaleRead refs.denominator)).toNat = 0)
    (zeroValue : (store.read (scaleRead refs.zero)).toNat = 0) :
    let original := normalize spec (leftRaw (preparationInput (store.read input)))
      (rightRaw (preparationInput (store.read input)))
    let final := (storedPreparationStep (model := model) order input refs half store).1
    (final.read (scaleRead refs.modulusWide)).toNat = spec.modulus ∧
      (final.read (scaleRead refs.left)).toNat = original.left.val ∧
      (final.read (scaleRead refs.negatedRight)).toNat = (negateRight spec original).val := by
  let decoded := (preparationDecodeStep (model := model) input refs store).1
  let loaded := (storedPreparationConstantsStep (model := model) order refs decoded).1
  let scaled := (preparationScaleStep (model := model) refs half loaded).1
  let original := normalize spec (leftRaw (preparationInput (store.read input)))
      (rightRaw (preparationInput (store.read input)))
  have raw := preparationDecode_values (model := model) input refs separate.native store
  have initialDenominator : (decoded.read (scaleRead refs.denominator)).toNat = 0 :=
    (congrArg CShape.Value.toNat (preparationDecode_read_other (model := model) input refs
      (scaleRead refs.denominator) (key_free refs separate.native 0 4 (by decide))
      (key_free refs separate.native 1 4 (by decide))
      (key_free refs separate.native 2 4 (by decide))
      store)).trans denominatorZero
  have decodedOrder : (decoded.read order).toNat = spec.modulus :=
    (congrArg CShape.Value.toNat (preparationDecode_read_other (model := model) input refs
      order decodedFree leftFree rightFree store)).trans orderValue
  have constants := storedPreparationConstants_values (model := model) spec order refs
    separate.native decoded decodedOrder initialDenominator
  have leftRawRead : loaded.read (scaleRead refs.rawLeft) =
      decoded.read (scaleRead refs.rawLeft) :=
    storedPreparationConstants_read_other (model := model) order refs (scaleRead refs.rawLeft)
      (key_free refs separate.native 3 1 (by decide))
      (key_free refs separate.native 4 1 (by decide)) decoded
  have rightRawRead : loaded.read (scaleRead refs.rawRight) =
      decoded.read (scaleRead refs.rawRight) :=
    storedPreparationConstants_read_other (model := model) order refs (scaleRead refs.rawRight)
      (key_free refs separate.native 3 2 (by decide))
      (key_free refs separate.native 4 2 (by decide)) decoded
  have scaleValues := preparationScale_nearest_values (model := model) spec refs half separate
    loaded constants.1 constants.2
  have leftValue : (scaled.read (scaleRead refs.left)).toNat = original.left.val := by
    refine scaleValues.1.trans ?_
    rw [leftRawRead]
    exact congrArg (fun value =>
      NearestResidue.quotient (value * spec.modulus) (2 ^ width) % spec.modulus) raw.1
  have rightValue : (scaled.read (scaleRead refs.right)).toNat = original.right.val := by
    refine scaleValues.2.trans ?_
    rw [rightRawRead]
    exact congrArg (fun value =>
      NearestResidue.quotient (value * spec.modulus) (2 ^ width) % spec.modulus) raw.2
  have modulusRead : scaled.read (scaleRead refs.modulusWide) =
      loaded.read (scaleRead refs.modulusWide) :=
    preparationScale_read_other (model := model) refs half (scaleRead refs.modulusWide)
      (key_free refs separate.native 5 3 (by decide))
      (key_free refs separate.native 6 3 (by decide))
      (key_free refs separate.native 7 3 (by decide))
      (key_free refs separate.native 8 3 (by decide))
      (half_free refs half separate 3) loaded
  have modulusValue : (scaled.read (scaleRead refs.modulusWide)).toNat = spec.modulus :=
    (congrArg CShape.Value.toNat modulusRead).trans constants.1
  have zeroRead : scaled.read (scaleRead refs.zero) = store.read (scaleRead refs.zero) :=
    (preparationScale_read_other (model := model) refs half (scaleRead refs.zero)
      (key_free refs separate.native 5 10 (by decide))
      (key_free refs separate.native 6 10 (by decide))
      (key_free refs separate.native 7 10 (by decide))
      (key_free refs separate.native 8 10 (by decide))
      (half_free refs half separate 10) loaded).trans
      ((storedPreparationConstants_read_other (model := model) order refs (scaleRead refs.zero)
        (key_free refs separate.native 3 10 (by decide))
        (key_free refs separate.native 4 10 (by decide)) decoded).trans
        (preparationDecode_read_other (model := model) input refs (scaleRead refs.zero)
          (key_free refs separate.native 0 10 (by decide))
          (key_free refs separate.native 1 10 (by decide))
          (key_free refs separate.native 2 10 (by decide)) store))
  have finalModulus := preparationFinalize_read_other (model := model) refs (scaleRead
    refs.modulusWide)
    (key_free refs separate.native 9 3 (by decide)) (key_free refs separate.native 12 3 (by decide))
    (key_free refs separate.native 11 3 (by decide)) scaled
  have finalLeft := preparationFinalize_read_other (model := model) refs (scaleRead refs.left)
    (key_free refs separate.native 9 7 (by decide)) (key_free refs separate.native 12 7 (by decide))
    (key_free refs separate.native 11 7 (by decide)) scaled
  have finalNegative := preparationFinalize_original_value (model := model) spec refs
    separate.native scaled modulusValue
    (by rw [rightValue]; exact original.right.isLt)
    ((congrArg CShape.Value.toNat zeroRead).trans zeroValue)
  exact ⟨(congrArg CShape.Value.toNat finalModulus).trans modulusValue,
    (congrArg CShape.Value.toNat finalLeft).trans leftValue,
    finalNegative.trans (by rw [rightValue]; rfl)⟩


/-- The complete nearest prefix preserves every caller read outside its fourteen actual cells. -/
lemma storedPreparationBody_read_other (order : CInputRef ctx (.unsignedWord orderWidth))
    (input : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (refs : PreparationRefs ctx width)
    (half : CWriteRef ctx (.unsignedWord (width + (width + 1))))
    {shape : CShape} (other : CInputRef ctx shape)
    (free : ∀ index : Fin 13, refs.key index ∉ other.storageKeys)
    (halfFree : half.key ∉ other.storageKeys) (store : Store ctx) :
    (storedPreparationStep (model := model) order input refs half store).1.read other =
      store.read other :=
  (preparationFinalize_read_other (model := model) refs other (free 9) (free 12) (free 11) _).trans
    ((preparationScale_read_other (model := model) refs half other
      (free 5) (free 6) (free 7) (free 8) halfFree _).trans
      ((storedPreparationConstants_read_other (model := model) order refs other
        (free 3) (free 4) _).trans
        (preparationDecode_read_other (model := model) input refs other (free 0) (free 1)
          (free 2) store)))

end

end QuantumAlg.ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Nearest
