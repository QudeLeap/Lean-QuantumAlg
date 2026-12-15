/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Character.Low
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute
import all QuantumAlg.Primitives.MeasuredUncompute.Character
import all QuantumAlg.Components.Encoded.BitGates.Word.PhaseCorrection
import all QuantumAlg.Core.Base.UnitaryCircuit.Adjoint
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Frame.Field
import all QuantumAlg.Primitives.WalshHadamard.Mathematics

/-!
# Actual recomputation consumes arbitrary full masks at a zero-high target boundary

The program remains the original compute, literal selected Z gates, and its
actual inverse. Only its character is reduced to the logical field width.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Character

noncomputable section

open EncodedBit.Word

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {capacity fieldWidth : Nat}

lemma selected_sign_low (within : fieldWidth ≤ capacity)
    (word : EncodedBit.Word encoding capacity) (state : Data) (value mask : Fin (2 ^ capacity))
    (reads : ∀ index, (word.bit index).get state = value.val.testBit index.val)
    (high : HighZero fieldWidth value) :
    PhaseCorrection.sign word state
        (PhaseCorrection.selected (fun index => mask.val.testBit index.val)) =
      WalshHadamard.walshSign (Frame.Field.lowWord fieldWidth mask)
        (Frame.Field.lowWord fieldWidth value) :=
  (MeasuredUncompute.measuredCorrection_sign_walsh word state value mask reads).trans
    (walshSign_low within mask value high)

lemma recompute_phase_low (within : fieldWidth ≤ capacity)
    (physical : QubitLayout encoding.width)
    (compute : UnitaryCircuit AlgorithmGate.model .empty physical.toQuantum)
    {environment : OracleModel.empty.Interpretation} {step : Data → Data}
    (realizes : UnitaryCircuit.Realizes encoding compute environment step)
    (word : EncodedBit.Word encoding capacity) (state : Data) (value mask : Fin (2 ^ capacity))
    (reads : ∀ index, (word.bit index).get (step state) = value.val.testBit index.val)
    (high : HighZero fieldWidth value) :
    ((MeasuredUncompute.Recompute.program physical compute word
      (fun index => mask.val.testBit index.val)).applyVec environment)
        (NormalizedVector.ket (R := physical.toQuantum.register)
          (physical.basisEquiv.symm (encoding.encode state))).vec =
      WalshHadamard.walshSign (Frame.Field.lowWord fieldWidth mask)
        (Frame.Field.lowWord fieldWidth value) •
        (NormalizedVector.ket (R := physical.toQuantum.register)
          (physical.basisEquiv.symm (encoding.encode state))).vec := by
  rw [MeasuredUncompute.Recompute.recompute_phase_ket physical compute realizes,
    selected_sign_low within word (step state) value mask reads high]

lemma recompute_cancels_low (within : fieldWidth ≤ capacity)
    (physical : QubitLayout encoding.width)
    (compute : UnitaryCircuit AlgorithmGate.model .empty physical.toQuantum)
    {environment : OracleModel.empty.Interpretation} {step : Data → Data}
    (realizes : UnitaryCircuit.Realizes encoding compute environment step)
    (word : EncodedBit.Word encoding capacity) (state : Data) (value mask : Fin (2 ^ capacity))
    (reads : ∀ index, (word.bit index).get (step state) = value.val.testBit index.val)
    (high : HighZero fieldWidth value) :
    ((MeasuredUncompute.Recompute.program physical compute word
      (fun index => mask.val.testBit index.val)).applyVec environment)
        (WalshHadamard.walshSign (Frame.Field.lowWord fieldWidth mask)
          (Frame.Field.lowWord fieldWidth value) •
          (NormalizedVector.ket (R := physical.toQuantum.register)
            (physical.basisEquiv.symm (encoding.encode state))).vec) =
      (NormalizedVector.ket (R := physical.toQuantum.register)
        (physical.basisEquiv.symm (encoding.encode state))).vec := by
  rw [← walshSign_low within mask value high]
  exact MeasuredUncompute.Recompute.recompute_cancels_measured_ket physical compute realizes
    word state value mask reads

lemma recompute_reference_low (within : fieldWidth ≤ capacity)
    (physical : QubitLayout encoding.width)
    (compute : UnitaryCircuit AlgorithmGate.model .empty physical.toQuantum)
    {environment : OracleModel.empty.Interpretation} {step : Data → Data}
    (realizes : UnitaryCircuit.Realizes encoding compute environment step)
    (word : EncodedBit.Word encoding capacity) (state : Data) (value mask : Fin (2 ^ capacity))
    (reads : ∀ index, (word.bit index).get (step state) = value.val.testBit index.val)
    (high : HighZero fieldWidth value) {Reference : Register}
    (row : physical.toQuantum.register.Index) (left right : Reference.Index) :
    UnitaryOperator.prodTensor ((MeasuredUncompute.Recompute.program physical compute word
      (fun index => mask.val.testBit index.val)).matrix environment)
        (1 : UnitaryOperator Reference) (row, left)
        (physical.basisEquiv.symm (encoding.encode state), right) =
      if row = physical.basisEquiv.symm (encoding.encode state) ∧ left = right then
        WalshHadamard.walshSign (Frame.Field.lowWord fieldWidth mask)
          (Frame.Field.lowWord fieldWidth value) else 0 := by
  rw [MeasuredUncompute.Recompute.recompute_reference_entry physical compute realizes,
    selected_sign_low within word (step state) value mask reads high]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Character
