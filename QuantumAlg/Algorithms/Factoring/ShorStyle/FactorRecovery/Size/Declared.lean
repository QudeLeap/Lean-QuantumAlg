/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.FactorRecovery.Size.HalfOrder
import all QuantumAlg.Algorithms.Factoring.ShorStyle.FactorRecovery.Scope
import all QuantumAlg.Algorithms.Factoring.ShorStyle.FactorRecovery.Construction
import all QuantumAlg.Algorithms.Factoring.ShorStyle.FactorRecovery.Scan
import all QuantumAlg.Components.Classical.ConstantWord.Size
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Size
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-! # Independent size of an original declared Shor factor-recovery visit -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.FactorRecovery

open Execution ClassicalRoutines

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {N : Nat}

private lemma into_size {width phase : Nat}
    (spec : ClassicalAlgorithms.OrderRecovery.Spec width phase)
    (base : CInputRef ctx (.canonicalResidue width)) (sample : CInputRef ctx (.bits phase))
    (output : CWriteRef ctx (OrderRecovery.Native.outputShape phase)) :
    (OrderRecovery.Native.into (model := model) spec base sample output).size =
      28 * (phase + 1) + 70 + 4 * (width + 1) := by
  rw [OrderRecovery.Native.into, OrderRecovery.Native.Runtime.scope_size,
    OrderRecovery.Native.body_size]
  change 13 + (28 * (phase + 1) + 57 + 4 * (width + 1)) = _
  omega

private lemma even_size (cells : NativeFactorTail.Cells ctx N)
    (output : CWriteRef ctx (.option (.unsignedWord (modulusBits N)))) :
    (NativeFactorTail.evenModulus (model := model) cells output).size = 4 * modulusBits N + 7 := by
  simp only [NativeFactorTail.evenModulus, Circuit.circuit_seq_size, ConstantWord.constantWord_size,
    BitWord.instruction, Circuit.circuit_classical_size]
  omega

private lemma recovered_size (source : Input N)
    (parameter : CInputRef ctx (ParameterShape (modulusBits N)))
    (phase : CInputRef ctx (.bits (phaseBits N))) (cells : NativeFactorTail.Cells ctx N)
    (output : CWriteRef ctx (.option (.unsignedWord (modulusBits N)))) :
    (NativeFactorTail.recovered (model := model) source parameter phase cells output).size =
      46 * (phaseBits N + 1) + 24 * (modulusBits N + 1) + 212 := by
  simp only [NativeFactorTail.recovered, NativeFactorTail.dispatch, NativeFactorTail.checkedOrder,
    NativeFactorTail.guardOrder, NativeFactorTail.guardChoice, NativeFactorTail.reduce,
    Circuit.circuit_seq_size, Circuit.circuit_ifBit_size, into_size, NativeHalfPower.code_size,
    NativeHalfFactorScope.code_size, BitWord.instruction, Circuit.circuit_classical_size]
  omega

private lemma tail_size_le (source : Input N)
    (parameter : CInputRef ctx (ParameterShape (modulusBits N)))
    (phase : CInputRef ctx (.bits (phaseBits N))) (cells : NativeFactorTail.Cells ctx N)
    (output : CWriteRef ctx (.option (.unsignedWord (modulusBits N)))) :
    (NativeFactorTail.code (model := model) source parameter phase cells output).size ≤
      46 * (phaseBits N + 1) + 24 * (modulusBits N + 1) + 212 := by
  unfold NativeFactorTail.code
  split
  · rw [even_size]
    omega
  · rw [recovered_size]

private lemma scope_size_le (source : Input N)
    (parameter : CInputRef ctx (ParameterShape (modulusBits N)))
    (phase : CInputRef ctx (.bits (phaseBits N)))
    (output : CWriteRef ctx (.option (.unsignedWord (modulusBits N)))) :
    (NativeFactorScope.code (model := model) source parameter phase output).size ≤
      46 * (phaseBits N + 1) + 24 * (modulusBits N + 1) + 219 := by
  have bound := tail_size_le (model := model) source
    (NativeFactorScope.liftInput parameter) (NativeFactorScope.liftInput phase)
    (NativeFactorScope.cells ctx N) (NativeFactorScope.liftWrite output)
  change 1 + (1 + (1 + (1 + (1 + (1 + (1 +
    (NativeFactorScope.body (model := model) source parameter phase output).size)))))) ≤ _
  unfold NativeFactorScope.body
  omega

/-- The literal size allowance for a recovery visit and its first-success selector. -/
def declaredVisitSize (N : Nat) : Nat :=
  46 * (phaseBits N + 1) + 24 * (modulusBits N + 1) + 231

private lemma selection_size (cells : NativeFactorScan.Cells ctx N)
    (output : CWriteRef ctx (.option (.unsignedWord (modulusBits N)))) :
    (NativeFactorScan.selection (model := model) cells output).size = 11 := rfl

/-- The allowance counts the entire original recovery syntax and both native selector arms. -/
lemma declaredVisit_size_le (source : Input N) (inputs : NativeFactorScan.Inputs ctx N)
    (cells : NativeFactorScan.Cells ctx N)
    (output : CWriteRef ctx (.option (.unsignedWord (modulusBits N)))) :
    (NativeFactorScan.visit (model := model) source inputs cells output).size ≤
      declaredVisitSize N := by
  have bound := scope_size_le (model := model) source inputs.parameter inputs.phase output
  rw [NativeFactorScan.visit, Circuit.circuit_seq_size, selection_size, declaredVisitSize]
  omega

end

end QuantumAlg.Factoring.ShorStyle.Canonical.FactorRecovery
