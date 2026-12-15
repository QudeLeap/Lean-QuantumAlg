/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Load

/-! # The original readable stored modulus selects the real paid native main-mask word -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime

noncomputable section

open QuantumAlg Execution EncodedBit MAU.Inversion.SharedEEA

variable {w : Nat} {ctx : RuntimeCtx .quantum}
  (input : CInputRef ctx (.unsignedWord (w + 1)))

/-- Numeric positions are cast into the complete original source word before MSB reversal. -/
lemma modulusInputs_read (store : Store ctx) (index : Fin (w + 1)) :
    (store.read (modulusInputs input index)).toBool =
      (store.read input).toNat.testBit index.val :=
  StoredWordInput.input_lsb input store index

private lemma actual_modulus_bits (modulus : Nat) (store : Store ctx)
    (read : (store.read input).toNat = modulus) :
    ∀ index, (store.read (modulusInputs input index)).toBool = modulus.testBit index.val :=
  fun index => (modulusInputs_read input store index).trans
    (congrArg (fun value : Nat => value.testBit index.val) read)

/-- The real paid source references, rather than free bit predicates, give the original word. -/
lemma forward_word_stored (modulus : Nat) (within : modulus.size ≤ w + 1) (store : Store ctx)
    (read : (store.read input).toNat = modulus) :
    StoredNative.word (modulusInputs input) (forwardChunks within) store =
      bankWord within
        (Work1Constant.gates modulus.size (BitVec.equivFin (InitialPortProgram.mask modulus)) ++
          InitialLengthWrite.gates modulus.size) :=
  forward_word_original modulus w within (modulusInputs input) store
    (actual_modulus_bits input modulus store read)

variable {services : ClassicalOracleModel}
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires) (scratch : CWriteRef ctx .bit)

/-- Paid clears/copies retain original p and give its true main mask and length word. -/
lemma forward_operator_stored (modulus : Nat) (within : modulus.size ≤ w + 1)
    (store : Store ctx) (read : (store.read input).toNat = modulus)
    (separate : scratch.key ∉ input.storageKeys)
    (environment : OracleModel.empty.Interpretation) (allowAllocation : Bool := true) :
    StoredNative.operator (allowAllocation := allowAllocation) (services := services)
      (QubitLayout.canonical _) sameWires (modulusInputs input) scratch
      (forwardChunks within) store environment =
        (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
          (bankWord within
            (Work1Constant.gates modulus.size
              (BitVec.equivFin (InitialPortProgram.mask modulus)) ++
                InitialLengthWrite.gates modulus.size))).matrix environment := by
  have sourceSeparate : ∀ index, scratch.key ∉ (modulusInputs input index).storageKeys :=
    fun _ => separate
  rw [StoredNative.operator_matrix (allowAllocation := allowAllocation) (QubitLayout.canonical _)
    sameWires (modulusInputs input) scratch (forwardChunks within) store sourceSeparate environment]
  rw [forward_word_stored input modulus within store read]

/-- The new reverse reads original p and reverses the complete lowered native word. -/
lemma backward_operator_stored (modulus : Nat) (within : modulus.size ≤ w + 1)
    (store : Store ctx) (read : (store.read input).toNat = modulus)
    (separate : scratch.key ∉ input.storageKeys)
    (environment : OracleModel.empty.Interpretation) (allowAllocation : Bool := true) :
    StoredNative.operator (allowAllocation := allowAllocation) (services := services)
      (QubitLayout.canonical _) sameWires (modulusInputs input) scratch
      (backwardChunks within) store environment =
        (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
          (bankWord within
            (Work1Constant.gates modulus.size
              (BitVec.equivFin (InitialPortProgram.mask modulus)) ++
                InitialLengthWrite.gates modulus.size)).reverse).matrix environment := by
  have sourceSeparate : ∀ index, scratch.key ∉ (modulusInputs input index).storageKeys :=
    fun _ => separate
  rw [StoredNative.operator_matrix (allowAllocation := allowAllocation) (QubitLayout.canonical _)
    sameWires (modulusInputs input) scratch (backwardChunks within) store
    sourceSeparate environment]
  rw [backward_word_original modulus w within (modulusInputs input) store
    (actual_modulus_bits input modulus store read)]

/-- The reverse following this real forward uses p from its genuine intermediate complete Store. -/
lemma backward_after_forward_operator_stored (modulus : Nat) (within : modulus.size ≤ w + 1)
    (store : Store ctx) (read : (store.read input).toNat = modulus)
    (separate : scratch.key ∉ input.storageKeys)
    (environment : OracleModel.empty.Interpretation) (allowAllocation : Bool := true) :
    StoredNative.operator (allowAllocation := allowAllocation) (services := services)
      (QubitLayout.canonical _) sameWires (modulusInputs input) scratch
      (backwardChunks within)
      (StoredNative.record (allowAllocation := allowAllocation) (services := services)
        (QubitLayout.canonical _) sameWires (modulusInputs input) scratch
        (forwardChunks within) store).1 environment =
          (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
            (bankWord within
              (Work1Constant.gates modulus.size
                (BitVec.equivFin (InitialPortProgram.mask modulus)) ++
                  InitialLengthWrite.gates modulus.size)).reverse).matrix environment := by
  have retained := forward_record_input (allowAllocation := allowAllocation)
    (services := services) within sameWires input scratch store separate
  have actualRead := (congrArg CShape.Value.toNat retained).trans read
  exact backward_operator_stored input sameWires scratch modulus within _ actualRead
    separate environment allowAllocation

end

end Inversion.Runtime

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
