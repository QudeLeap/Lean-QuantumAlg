/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Sub.Correctness
import all QuantumAlg.Components.Classical.Modular.NativePower.ScopedLaws
import all QuantumAlg.Core.Execution.Store.Ext

/-!
# Complete stored-parameter field writes

The actual shared-modulus programs retain their total finite-word semantics.
A stored modulus guard identifies multiplication and raw subtraction with the
original specification expressions. No canonical-right assumption is needed
for the exact raw subtraction equality, and no coprimality premise is added.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Field.Native.Shared

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular Modular.NativePower

noncomputable section

private lemma value_word_eq {bits : Nat} (first second : CShape.Word bits)
    (same : first.toNat = second.toNat) : first = second := by
  cases first with
  | unsignedWord first =>
    cases second with
    | unsignedWord second => exact congrArg CShape.Value.unsignedWord (Fin.ext same)

variable {width : Nat}

/-- The original raw finite subtraction expression is preserved on every operand word. -/
lemma subValue_eq_subtractionWord (spec : ModulusSpec width)
    (left right : CShape.Word width) (modulus : CShape.Word (width + 1))
    (represents : modulus.toNat = spec.modulus) :
    subValue left right modulus = subtractionWord spec left right := by
  have same : modulus = subtractionModulusWord spec :=
    value_word_eq _ _ (represents.trans (subtractionModulusWord_toNat spec).symm)
  rw [same]
  rfl

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind}

/-- Real runtime multiplication returns precisely its sole canonical result write. -/
lemma runtimeMultiplyStep_store (spec : ModulusSpec width)
    (left right : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) (store : Store ctx)
    (represents : (store.read modulus).toNat = spec.modulus) :
    (scopedMultiplyStep (model := model) left right modulus output store).1 =
      store.write output (CShape.wordOfNat width
        ((store.read left).toNat * (store.read right).toNat % spec.modulus)) := by
  apply Store.store_eq_write_of_read_frame
  · apply value_word_eq
    have positive : 0 < (store.read modulus).toNat := by
      rw [represents]
      exact modulusSpec_modulus_pos spec
    have fits : (store.read modulus).toNat ≤ 2 ^ width := by
      rw [represents]
      exact spec.le_capacity
    have actual := nativePower_scopedMultiply_toNat (model := model)
      left right modulus output store positive fits
    rw [represents] at actual
    have fitted : (store.read left).toNat * (store.read right).toNat % spec.modulus <
        2 ^ width :=
      lt_of_lt_of_le (Nat.mod_lt _ (modulusSpec_modulus_pos spec)) spec.le_capacity
    exact actual.trans (Nat.mod_eq_of_lt fitted).symm
  · intro shape input separate
    exact nativePower_scopedMultiply_read_other (model := model)
      left right modulus output (.storage input)
      (by simpa [CInputRef.storageKeys] using separate) store

/-- Runtime subtraction keeps the original raw wrapping result as its single caller write. -/
lemma runtimeSubStep_store (spec : ModulusSpec width)
    (left right : CInputRef ctx (.unsignedWord width))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) (store : Store ctx)
    (represents : (store.read (Modular.Reduce.Native.reductionRead modulus)).toNat =
      spec.modulus) :
    (subIntoWordStep (environment := environment) left right modulus output store).1 =
      store.write output (subtractionWord spec (store.read left) (store.read right)) := by
  rw [sharedSubIntoWordStep_store, subValue_eq_subtractionWord spec _ _ _ represents]

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Field.Native.Shared
