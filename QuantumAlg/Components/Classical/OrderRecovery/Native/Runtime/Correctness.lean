/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Execution
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Scan.Agreement
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Correctness
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Frame

/-!
# Complete runtime recovery of the original source result

The genuine fresh recovery fields establish every separation needed by scan
agreement. Initialization retains the actual modulus read. The new complete
program therefore writes exactly the original recoverUnitOrder output for
the original represented input. No correctness or action certificate is
required from its caller, and no source precision or success premise changes.
-/

namespace QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime

open Execution ClassicalAlgorithms.OrderRecovery

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {modulusWidth phaseBits : Nat}

/-- Genuine fresh fields close scan separation and yield complete original-store agreement. -/
lemma into_store_agrees (spec : Spec modulusWidth phaseBits)
    (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (sample : CInputRef ctx (.bits phaseBits))
    (output : CWriteRef ctx (outputShape phaseBits)) (store : Store ctx)
    (represented : store.read modulus = .unsignedWord spec.modulusSpec.extendedWord) :
    (intoStep (model := model) modulus base sample output store).1 =
      (Native.intoStep (model := model) spec base sample output store).1 := by
  let initialized := initializeScanStep (model := model) ctx modulusWidth phaseBits sample
    (enterRecoveryFields modulusWidth (phaseBits + 1) recoveryFields store)
  have agreement := iterate_store_agrees spec.modulusSpec
    (underRecoveryFields modulusWidth (phaseBits + 1) recoveryFields modulus)
    (underRecoveryFields modulusWidth (phaseBits + 1) recoveryFields base)
    (recoveryCells ctx modulusWidth (phaseBits + 1))
    (nativeRecovery_scan_input_separate modulusWidth (phaseBits + 1) modulus)
    (finiteCandidateFuel phaseBits) initialized.1
    ((nativeRecovery_initialize_read_original modulusWidth phaseBits sample store modulus).trans
      represented)
  have packed := congrArg
    (fun scanned => scanned.applyOp (packRecoveredOp (modulusWidth := modulusWidth) output))
    agreement
  simp only [intoStep, Native.intoStep, nativeRecovery_scope_store]
  exact congrArg (leaveRecoveryFields ctx modulusWidth (phaseBits + 1) recoveryFields) packed

/-- The actual complete runtime program writes exactly the original source's optional word. -/
lemma nativeRecovery_into_result (spec : Spec modulusWidth phaseBits) (input : Input spec)
    (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (sample : CInputRef ctx (.bits phaseBits))
    (output : CWriteRef ctx (outputShape phaseBits)) (store : Store ctx)
    (modulusValue : store.read modulus = .unsignedWord spec.modulusSpec.extendedWord)
    (baseValue : store.read base = .canonicalResidue input.base)
    (sampleValue : store.read sample = .bits input.terminalBits) :
    (intoStep (model := model) modulus base sample output store).1.read (cellRead output) =
      encodeOutput (recoverUnitOrder spec input) := by
  rw [into_store_agrees spec modulus base sample output store modulusValue]
  exact Native.nativeRecovery_into_result spec input base sample output store baseValue sampleValue

/-- Decoding the actual final option returns the same original source recovery result. -/
lemma nativeRecovery_into_decoded_result
    (spec : Spec modulusWidth phaseBits) (input : Input spec)
    (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (sample : CInputRef ctx (.bits phaseBits))
    (output : CWriteRef ctx (outputShape phaseBits)) (store : Store ctx)
    (modulusValue : store.read modulus = .unsignedWord spec.modulusSpec.extendedWord)
    (baseValue : store.read base = .canonicalResidue input.base)
    (sampleValue : store.read sample = .bits input.terminalBits) :
    decodeOutput ((intoStep (model := model) modulus base sample output store).1.read
      (cellRead output)) = recoverUnitOrder spec input :=
  (congrArg decodeOutput (nativeRecovery_into_result spec input modulus base sample output
    store modulusValue baseValue sampleValue)).trans (nativeRecovery_decode_encode _)

end

end QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime
