/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.FactorRecovery.HalfOrder.Selection.Scope
import all QuantumAlg.Algorithms.Factoring.ShorStyle.FactorRecovery.HalfOrder.Selection
import all QuantumAlg.Algorithms.Factoring.ShorStyle.FactorRecovery.HalfOrder.GCD
import all QuantumAlg.Algorithms.Factoring.ShorStyle.FactorRecovery.HalfOrder.GCD.Adjacent
import all QuantumAlg.Algorithms.Factoring.ShorStyle.FactorRecovery.HalfOrder.Power
import all QuantumAlg.Components.Classical.ConstantWord.Size
import all QuantumAlg.Components.Classical.NumberTheory.FactorRange
import all QuantumAlg.Components.Classical.NumberTheory.GCD.Size
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-! # Static size of the original half-order power and gcd selection -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.FactorRecovery

open Execution ClassicalRoutines

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {N : Nat}

/-- The original half-order scope stores one shift and the fixed-modulus power program. -/
lemma NativeHalfPower.code_size (source : Input N)
    (base : CInputRef ctx (.canonicalResidue (modulusBits N)))
    (order : CInputRef ctx (.unsignedWord (phaseBits N + 1)))
    (output : CWriteRef ctx (.unsignedWord (modulusBits N))) :
    (NativeHalfPower.code (model := model) source base order output).size =
      18 * (phaseBits N + 1) + 15 + 4 * (modulusBits N + 1) := by
  simp only [NativeHalfPower.code, NativeHalfPower.body, Circuit.circuit_workspace_size,
    Circuit.circuit_seq_size, BitWord.instruction, Circuit.circuit_classical_size,
    OrderRecovery.Native.power_size]
  omega

private lemma adjacent_size {width : Nat} (successor : Bool)
    (input : CInputRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (.unsignedWord (width + 1))) :
    (NativeAdjacentWord.code (model := model) successor input output).size =
      if successor then 3 else 7 := by
  cases successor <;> rfl

private lemma gcd_size (successor : Bool)
    (halfPower : CInputRef ctx (.unsignedWord (modulusBits N)))
    (output : CWriteRef ctx (.unsignedWord (modulusBits N + 1))) :
    (NativeHalfGCD.code (model := model) successor halfPower output).size =
      4 * (modulusBits N + 1) + (if successor then 36 else 40) := by
  have bodySize : (NativeHalfGCD.body (model := model) successor halfPower output).size =
      4 * (modulusBits N + 1) + (if successor then 34 else 38) := by
    simp only [NativeHalfGCD.body, NativeHalfGCD.gcdTail, Circuit.circuit_seq_size,
      adjacent_size, ConstantWord.constantWord_size, BitWord.instruction,
      Circuit.circuit_classical_size, NumberTheory.GCD.lexicalBody_size]
    cases successor
    · change 1 + 7 + (1 + (4 * (modulusBits N + 1) + 1) + (1 + 1 + 26)) =
        4 * (modulusBits N + 1) + 38
      omega
    · change 1 + 3 + (1 + (4 * (modulusBits N + 1) + 1) + (1 + 1 + 26)) =
        4 * (modulusBits N + 1) + 34
      omega
  change 1 + (1 + (NativeHalfGCD.body (model := model) successor halfPower output).size) = _
  rw [bodySize]
  cases successor
  · change 1 + (1 + (4 * (modulusBits N + 1) + 38)) = 4 * (modulusBits N + 1) + 40
    omega
  · change 1 + (1 + (4 * (modulusBits N + 1) + 34)) = 4 * (modulusBits N + 1) + 36
    omega

private lemma range_size {width : Nat} (refs : NumberTheory.FactorRange.Refs ctx width) :
    (NumberTheory.FactorRange.code (model := model) refs).size = 5 := rfl

private lemma pack_size (cells : NativeHalfFactor.Cells ctx N)
    (output : CWriteRef ctx (.option (.unsignedWord (modulusBits N)))) :
    (NativeHalfFactor.pack (model := model) cells output).size = 3 := rfl

private lemma factor_size
    (halfPower : CInputRef ctx (.unsignedWord (modulusBits N)))
    (cells : NativeHalfFactor.Cells ctx N)
    (output : CWriteRef ctx (.option (.unsignedWord (modulusBits N)))) :
    (NativeHalfFactor.code (model := model) halfPower cells output).size =
      8 * (modulusBits N + 1) + 97 := by
  have lower : (NativeHalfGCD.code (model := model) false halfPower cells.candidate).size =
      4 * (modulusBits N + 1) + 40 := gcd_size false halfPower cells.candidate
  have upper : (NativeHalfGCD.code (model := model) true halfPower cells.candidate).size =
      4 * (modulusBits N + 1) + 36 := gcd_size true halfPower cells.candidate
  simp only [NativeHalfFactor.code, NativeHalfFactor.choose, NativeHalfFactor.right,
    Circuit.circuit_seq_size, Circuit.circuit_ifBit_size, lower, upper, range_size, pack_size]
  omega

/-- Both stored gcd paths, both comparison programs, and every lexical scope are counted. -/
lemma NativeHalfFactorScope.code_size
    (halfPower : CInputRef ctx (.unsignedWord (modulusBits N)))
    (output : CWriteRef ctx (.option (.unsignedWord (modulusBits N)))) :
    (NativeHalfFactorScope.code (model := model) halfPower output).size =
      16 * (modulusBits N + 1) + 107 := by
  have bodySize : (NativeHalfFactorScope.body (model := model) halfPower output).size =
      16 * (modulusBits N + 1) + 101 := by
    simp only [NativeHalfFactorScope.body, Circuit.circuit_seq_size,
      ConstantWord.constantWord_size, factor_size]
    omega
  change 1 + (1 + (1 + (1 + (1 + (1 +
    (NativeHalfFactorScope.body (model := model) halfPower output).size))))) = _
  rw [bodySize]
  omega

end

end QuantumAlg.Factoring.ShorStyle.Canonical.FactorRecovery
