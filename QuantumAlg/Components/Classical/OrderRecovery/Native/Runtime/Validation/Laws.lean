/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Validation
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Validation.Laws
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Borrowed.Agreement

/-!
# Actual modular-return predicate from runtime inputs

The mathematical modulus identifies the actual stored word only in the proof.
The same runtime program accepts precisely a positive candidate returning the
stored base to one modulo that word. All other original reads survive except
the three declared writable result cells, as in the original validator.
-/

namespace QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime

open Execution ClassicalAlgorithms.Modular

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {modulusWidth candidateWidth : Nat}

/-- Actual candidate validation computes positivity and modular return of the represented input. -/
lemma nativeValidation_result (spec : ModulusSpec modulusWidth)
    (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (candidate zero : CInputRef ctx (.unsignedWord candidateWidth))
    (one : CInputRef ctx (.unsignedWord modulusWidth))
    (power : CWriteRef ctx (.unsignedWord modulusWidth))
    (positive valid : CWriteRef ctx .bit)
    (different : valid.key ≠ positive.key)
    (positivePower : positive.key ≠ power.key)
    (positiveOne : positive.key ∉ one.storageKeys)
    (powerCandidate : power.key ∉ candidate.storageKeys)
    (powerZero : power.key ∉ zero.storageKeys)
    (powerOne : power.key ∉ one.storageKeys) (store : Store ctx)
    (input : Pow.Input spec candidateWidth)
    (represented :
      Modular.NativePower.Runtime.InputRepresents spec modulus base candidate store input)
    (zeroValue : (store.read zero).toNat = 0)
    (oneValue : (store.read one).toNat = 1) :
    ((validateStep (model := model) modulus base candidate zero one power
      positive valid store).1).read
      (cellRead valid) =
        .bit (decide (0 < input.exponent.val) &&
          decide (input.base.val ^ input.exponent.val % spec.modulus = 1)) := by
  change (validationChecksStore zero candidate (cellRead power) one positive valid
    (Modular.NativePower.Runtime.Borrowed.intoStep (model := model)
      modulus base candidate power store).1).read
      (cellRead valid) = _
  have powerValue :
      (((Modular.NativePower.Runtime.Borrowed.intoStep (model := model)
      modulus base candidate power store).1).read
        (cellRead power)).toNat = input.base.val ^ input.exponent.val % spec.modulus :=
    by rw [Modular.NativePower.Runtime.Borrowed.into_store_agrees_runtime]
       exact Modular.NativePower.Runtime.nativePower_into_toNat (model := model)
         spec modulus base candidate power store input represented
  rw [nativeValidation_checks_result zero candidate (cellRead power) one positive valid different
    (fun present => positivePower (List.mem_singleton.mp present)) positiveOne,
    Modular.NativePower.Runtime.Borrowed.nativePower_into_read_other (model := model)
      modulus base candidate power
      store zero powerZero,
    Modular.NativePower.Runtime.Borrowed.nativePower_into_read_other (model := model)
      modulus base candidate power
      store candidate
      powerCandidate,
    Modular.NativePower.Runtime.Borrowed.nativePower_into_read_other (model := model)
      modulus base candidate power
      store one powerOne,
    powerValue,
    zeroValue, oneValue, represented.2.2]
  rfl

/-- Validation changes no original structural input beyond its power and two comparison cells. -/
lemma nativeValidation_read_other
    (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (candidate zero : CInputRef ctx (.unsignedWord candidateWidth))
    (one : CInputRef ctx (.unsignedWord modulusWidth))
    (power : CWriteRef ctx (.unsignedWord modulusWidth))
    (positive valid : CWriteRef ctx .bit) {shape : CShape} (other : CInputRef ctx shape)
    (powerFree : power.key ∉ other.storageKeys)
    (positiveFree : positive.key ∉ other.storageKeys)
    (validFree : valid.key ∉ other.storageKeys) (store : Store ctx) :
    ((validateStep (model := model) modulus base candidate zero one power
      positive valid store).1).read
      other =
      store.read other := by
  unfold validateStep validationChecksStep
  simp only [BitWord.instructionStep]
  rw [Store.read_applyOp_of_not_mem_storageKeys _ (candidateValidOp positive valid) other validFree,
    Store.read_applyOp_of_not_mem_storageKeys _ (candidateReturnOp (cellRead power) one valid)
      other validFree,
    Store.read_applyOp_of_not_mem_storageKeys _ (candidatePositiveOp zero candidate positive)
      other positiveFree,
    Modular.NativePower.Runtime.Borrowed.nativePower_into_read_other (model := model)
      modulus base candidate power
      store other powerFree]

end

end QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime
