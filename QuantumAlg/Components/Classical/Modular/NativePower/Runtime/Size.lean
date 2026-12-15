/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Construction
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-!
# Independent static size of runtime-modulus power

Both stored bit arms and every expanded exponent position are counted.
The bound depends only on the declared exponent width. Modulus and base
values never select syntax, and the extended modulus copy is a real node.
-/

namespace QuantumAlg.ClassicalRoutines.Modular.NativePower.Runtime

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width exponentWidth : Nat}

/-- Two actual lexical cells surround all three full-product reduction instructions. -/
lemma scopedMultiply_size (left right : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) :
    (scopedMultiply (model := model) left right modulus output).size = 7 := by
  simp only [scopedMultiply, placedMultiply, multiplyBody, Circuit.circuit_workspace_size,
    Circuit.circuit_seq_size, BitWord.instruction, Circuit.circuit_classical_size]

/-- Each stored bit includes its mandatory square, true multiplication and false identity arm. -/
lemma bitCircuit_size (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) (bit : CInputRef ctx .bit) :
    (bitCircuit (model := model) base modulus output bit).size = 17 := by
  simp only [bitCircuit, multiplyChoice, CShape.Value.toBool, ite_true, Bool.false_eq_true,
    ite_false, Circuit.circuit_seq_size, Circuit.circuit_ifBit_size,
    scopedMultiply_size, Circuit.circuit_id_size]

/-- Expanded static exponent traversal counts its sequencing node at every position. -/
lemma foldBits_size (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) (bits : List (CInputRef ctx .bit)) :
    (foldBits (model := model) base modulus output bits).size = 18 * bits.length + 1 := by
  induction bits with
  | nil => simp only [foldBits, Circuit.circuit_id_size, List.length_nil, Nat.mul_zero,
      Nat.zero_add]
  | cons bit rest ih =>
      rw [foldBits, Circuit.circuit_seq_size, bitCircuit_size, ih, List.length_cons]
      omega

/-- All source-addressed exponent positions are present even when their stored bits are zero. -/
lemma exponentCircuit_size (base : CInputRef ctx (.unsignedWord width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) :
    (exponentCircuit (model := model) base exponent modulus output).size =
      18 * exponentWidth + 1 := by
  simp only [exponentCircuit, foldBits_size, List.length_ofFn]

/-- Dimension-only size including all three workspaces and four setup/output operations. -/
public def codeSize (exponentWidth : Nat) : Nat := 18 * exponentWidth + 12

/-- The actual runtime-modulus program exactly realizes the independent static allowance. -/
lemma into_size (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width)) :
    (into (model := model) modulus base exponent output).size = codeSize exponentWidth := by
  simp only [into, powerBody, Circuit.circuit_workspace_size, Circuit.circuit_seq_size,
    BitWord.instruction, Circuit.circuit_classical_size, exponentCircuit_size]
  unfold codeSize
  omega

end

end QuantumAlg.ClassicalRoutines.Modular.NativePower.Runtime
