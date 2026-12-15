/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Retained
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Size
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Validation
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Scan.Iteration
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Scan.Placement
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Size
import all QuantumAlg.Components.Classical.ConstantWord.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-! # Static size of the native recovery with a compiled modulus -/

namespace QuantumAlg.ClassicalRoutines.OrderRecovery.Native

open ClassicalAlgorithms.Modular

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {modulusWidth width phaseBits : Nat}

private lemma power_size (spec : ModulusSpec modulusWidth)
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (exponent : CInputRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (.unsignedWord modulusWidth)) :
    (Modular.NativePower.into (model := model) spec base exponent output).size =
      18 * width + 12 + 4 * (modulusWidth + 1) := by
  simp only [Modular.NativePower.into, Modular.NativePower.powerBody,
    Circuit.circuit_workspace_size, Circuit.circuit_seq_size,
    BitWord.instruction, Circuit.circuit_classical_size]
  have exponentSize := Modular.NativePower.Runtime.exponentCircuit_size (model := model)
    (Modular.NativePower.wordRead (Modular.NativePower.baseCell ctx modulusWidth))
    (Modular.NativePower.underPower exponent modulusWidth)
    (Modular.NativePower.wordRead (Modular.NativePower.modulusCell ctx modulusWidth))
    (Modular.NativePower.accumulatorCell ctx modulusWidth)
  have modulusSize := ConstantWord.constantWord_size (model := model)
    (Modular.NativePower.modulusCell ctx modulusWidth) spec.modulus
  omega

private lemma validation_size (spec : ModulusSpec modulusWidth)
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (candidate zero : CInputRef ctx (.unsignedWord width))
    (one : CInputRef ctx (.unsignedWord modulusWidth))
    (power : CWriteRef ctx (.unsignedWord modulusWidth))
    (positive valid : CWriteRef ctx .bit) :
    (validate (model := model) spec base candidate zero one power positive valid).size =
      18 * width + 18 + 4 * (modulusWidth + 1) := by
  change
    1 + (Modular.NativePower.into (model := model) spec base candidate power).size + 5 = _
  rw [power_size]
  omega

private lemma visit_size (spec : ModulusSpec modulusWidth)
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth width)
    (division : CWriteRef ctx (cursorDivisionShape width)) :
    (visitWithDivision (model := model) spec base cells division).size =
      18 * width + 41 + 4 * (modulusWidth + 1) := by
  simp only [visitWithDivision, Circuit.circuit_seq_size, Runtime.candidate_size,
    validation_size, Runtime.selection_size]
  omega

private lemma slot_size (spec : ModulusSpec modulusWidth)
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth width) :
    (scanSlot (model := model) spec base cells).size =
      18 * width + 44 + 4 * (modulusWidth + 1) := by
  rw [scanSlot, Circuit.circuit_ifBit_size]
  simp only [Circuit.circuit_id_size, activeVisit, Circuit.circuit_workspace_size,
    placedVisit, visit_size]
  omega

private lemma scan_size (spec : ModulusSpec modulusWidth)
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (cells : ScanCells ctx modulusWidth width) (fuel : Nat) :
    (scan (model := model) spec base cells fuel).size =
      18 * width + 45 + 4 * (modulusWidth + 1) := by
  rw [scan, Circuit.circuit_iterate_size, slot_size]
  omega

private lemma body_size (spec : ClassicalAlgorithms.OrderRecovery.Spec modulusWidth phaseBits)
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (sample : CInputRef ctx (.bits phaseBits)) (output : CWriteRef ctx (outputShape phaseBits)) :
    (recoveryBody (model := model) spec base sample output).size =
      28 * (phaseBits + 1) + 57 + 4 * (modulusWidth + 1) := by
  simp only [recoveryBody, Circuit.circuit_seq_size, Runtime.initialization_size, scan_size,
    BitWord.instruction, Circuit.circuit_classical_size]
  omega

/-- The retained result, lexical cells, and every stored arm have a dimension-only allowance. -/
public def retainedCodeSize (modulusWidth phaseBits : Nat) : Nat :=
  28 * (phaseBits + 1) + 72 + 4 * (modulusWidth + 1)

lemma retainedCircuit_size
    (spec : ClassicalAlgorithms.OrderRecovery.Spec modulusWidth phaseBits)
    (input : CInputRef ctx (inputShape modulusWidth phaseBits))
    (key : StorageKey) (fresh : key ∉ ctx.keys) :
    (retainedCircuit (model := model) spec input key fresh).size =
      retainedCodeSize modulusWidth phaseBits := by
  rw [retainedCircuit, Circuit.circuit_seq_size, Circuit.circuit_retain_size, into,
    Runtime.scope_size, body_size]
  change 1 + 1 + (13 + (28 * (phaseBits + 1) + 57 + 4 * (modulusWidth + 1))) =
    28 * (phaseBits + 1) + 72 + 4 * (modulusWidth + 1)
  omega

end

end QuantumAlg.ClassicalRoutines.OrderRecovery.Native
