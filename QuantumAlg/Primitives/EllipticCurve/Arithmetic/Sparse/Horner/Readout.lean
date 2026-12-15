/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Operands

/-! # Exact readouts and original physical Horner control-port separation -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition

variable (params : Parameters) {Saved : Type} (saved : BinaryLabelEncoding Saved)

/-- Proof-side label readout; native instructions select the original physical port. -/
def operandMultiplierValue (port : MultiplierPort params saved) (source : Word params)
    (retained : Saved) : Bool :=
  match port with
  | .addend index => source.val.testBit index.val
  | .retained bit => bit.get retained

lemma operandMultiplierBit_get (port : MultiplierPort params saved)
    (state : OperandRegisters params Saved) :
    (operandMultiplierBit params saved port).get state =
      operandMultiplierValue params saved port state.1.1.1.1 state.2 := by
  cases port with
  | addend index => exact operandSourceBit_get params saved index state
  | retained bit => rfl

lemma operandSavedBit_get (bit : EncodedBit saved) (state : OperandRegisters params Saved) :
    (operandSavedBit params saved bit).get state = bit.get state.2 := rfl

lemma operandLatchBit_flip (state : OperandRegisters params Saved) :
    (operandLatchBit params saved).flip state =
      ((state.1.1, (!state.1.2.1, state.1.2.2)), state.2) := rfl

private lemma source_wire_value (index : Fin (width params)) :
    (operandSourceBit params saved index).wire.val = width params - 1 - index.val := rfl

private lemma latch_wire_value :
    (operandLatchBit params saved).wire.val = (encoding params).width := rfl

private lemma saved_wire_value (bit : EncodedBit saved) :
    (operandSavedBit params saved bit).wire.val =
      (Controlled.selectorEncoding params).width + bit.wire.val := rfl

lemma operandSaved_latch_ne (bit : EncodedBit saved) :
    (operandSavedBit params saved bit).wire ≠ (operandLatchBit params saved).wire := by
  intro same
  have positions := congrArg Fin.val same
  rw [saved_wire_value, latch_wire_value] at positions
  change (width params + width params + 1 + (1 + 1)) + bit.wire.val =
    width params + width params + 1 at positions
  omega

lemma operandMultiplier_latch_ne (port : MultiplierPort params saved) :
    (operandMultiplierBit params saved port).wire ≠ (operandLatchBit params saved).wire := by
  cases port with
  | addend index =>
      intro same
      have positions := congrArg Fin.val same
      change (operandSourceBit params saved index).wire.val =
        (operandLatchBit params saved).wire.val at positions
      rw [source_wire_value, latch_wire_value] at positions
      have bounded := index.isLt
      change width params - 1 - index.val = width params + width params + 1 at positions
      omega
  | retained bit => exact operandSaved_latch_ne params saved bit

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner
