/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Execution
import all QuantumAlg.Components.Classical.ConstantWord.Store

/-!
# Complete store agreement for the actual runtime modulus

The old literal loader and new runtime copy produce the same complete store
when the original modulus read represents the mathematical specification.
The remaining real exponent loop and output copy are identical. This theorem
compares stores only: the different setup paths and their resource counts
remain distinct, and no premise is added about the base or exponent values.
-/

namespace QuantumAlg.ClassicalRoutines.Modular.NativePower.Runtime

open Execution ClassicalAlgorithms.Modular

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width exponentWidth : Nat}

private lemma extended_word (spec : ModulusSpec width) :
    CShape.wordOfNat (width + 1) spec.modulus = .unsignedWord spec.extendedWord := by
  apply congrArg CShape.Value.unsignedWord
  apply Fin.ext
  exact Nat.mod_eq_of_lt (modulusSpec_modulus_lt_extended spec)

/-- The real modulus copy and complete old loader agree on every cell after base unpacking. -/
lemma loaded_store_agrees (spec : ModulusSpec width)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width)) (store : Store ctx)
    (represented : store.read modulus = .unsignedWord spec.extendedWord) :
    loadedStore modulus base (enterPower store width) =
      NativePower.loadedStore (model := model) spec base (enterPower store width) := by
  have actual : ((enterPower store width).applyOp (unpackBaseOp base)).read
      (underPower modulus width) = .unsignedWord spec.extendedWord := by
    rw [Store.read_applyOp_of_not_mem_storageKeys _ (unpackBaseOp base)
      (underPower modulus width) (nativePower_input_separation modulus width).2.1,
      nativePower_enterPower_read]
    exact represented
  unfold loadedStore NativePower.loadedStore
  rw [ConstantWord.constantWord_fold_store]
  change ((enterPower store width).applyOp (unpackBaseOp base)).write (modulusCell ctx width)
    (((enterPower store width).applyOp (unpackBaseOp base)).read (underPower modulus width)) = _
  rw [actual, extended_word]

/-- The actual accumulator initialization preserves complete agreement of the setup stores. -/
lemma initialized_store_agrees (spec : ModulusSpec width)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width)) (store : Store ctx)
    (represented : store.read modulus = .unsignedWord spec.extendedWord) :
    initializedStore modulus base (enterPower store width) =
      NativePower.initializedStore (model := model) spec base (enterPower store width) := by
  unfold initializedStore NativePower.initializedStore
  rw [loaded_store_agrees spec modulus base store represented]

/-- Actual exponent execution and matching releases return the same complete original store. -/
lemma into_store_agrees (spec : ModulusSpec width)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width)) (store : Store ctx)
    (represented : store.read modulus = .unsignedWord spec.extendedWord) :
    (intoStep (model := model) modulus base exponent output store).1 =
      (NativePower.intoStep (model := model) spec base exponent output store).1 := by
  let finish := fun initialized : Store (powerCtx ctx width) =>
    ((foldStep (model := model) (wordRead (baseCell ctx width))
      (wordRead (modulusCell ctx width)) (accumulatorCell ctx width)
      (List.ofFn (fun index : Fin exponentWidth =>
        CInputRef.wordBitGet (underPower exponent width) index)) initialized).1).applyOp
          (copyResultOp output)
  change leavePower (finish (initializedStore modulus base (enterPower store width))) =
    leavePower (finish (NativePower.initializedStore (model := model)
      spec base (enterPower store width)))
  rw [initialized_store_agrees spec modulus base store represented]

end

end QuantumAlg.ClassicalRoutines.Modular.NativePower.Runtime
