/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Core
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.WordUpdate
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Unlookup
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports.Field
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Frame.Field
import all QuantumAlg.Components.Gates.ClassicalMask.WordPair
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization.Fields
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization.Blank
import all QuantumAlg.Components.Encoded.Circuit.Placement

/-!
# Low stored-coordinate loads return the complete affine blank

The original field-width values become full capacity words by numerical zero
extension. This identity follows from the actual zero-coordinate blank and
the unchanged complementary positions. An arbitrary complete prefix remains
part of each physical basis column of the same paid loader.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Initialization

namespace Fields

open EncodedBit EncodedBit.WindowLookup Execution

noncomputable section

variable {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)

/-- Numerical zero extension describes the loaded physical value, without a classical operand. -/
def extend (value : Fin (2 ^ fieldWidth)) : Fin (2 ^ capacity) :=
  ⟨value.val, value.isLt.trans_le (Nat.pow_le_pow_right (by decide) within)⟩

private lemma full_get (port : WordPort) (index : Fin capacity) (state : Raw capacity) :
    ((resultWord (Nat.le_refl capacity) port).bit index).get state =
      (port.value state.1).val.testBit index.val :=
  (resultWord_get (Nat.le_refl capacity) port index state).trans
    (congrArg (fun value : Fin (2 ^ capacity) => value.val.testBit index.val)
      (WordPort.fieldValue_full capacity port state.1))

private lemma low_get_zero (port : WordPort) (state : Raw capacity)
    (zero : port.value state.1 = 0) (index : Fin fieldWidth) :
    ((resultWord within port).bit index).get state = false := by
  change ((resultWord (Nat.le_refl capacity) port).bit
    (Frame.Field.index within index)).get state = false
  rw [full_get, zero]
  exact Nat.zero_testBit _

/-- On an actual zero capacity word, a low-field setter is its complete zero-extended setter. -/
lemma set_field_zero (port : WordPort) (value : Fin (2 ^ fieldWidth)) (state : Raw capacity)
    (zero : port.value state.1 = 0) :
    resultSetConstant (resultWord within port) value state =
      resultSetConstant (resultWord (Nat.le_refl capacity) port) (extend within value) state := by
  apply Eq.symm
  apply resultSetConstant_eq_of_readouts (encoding_surjective capacity)
    (resultWord (Nat.le_refl capacity) port) (resultWord_distinct (Nat.le_refl capacity) port)
  · intro index
    by_cases low : index.val < fieldWidth
    · change ((resultWord within port).bit ⟨index.val, low⟩).get
          (resultSetConstant (resultWord within port) value state) =
        value.val.testBit index.val
      exact resultSetConstant_get (resultWord within port) (resultWord_distinct within port)
        value state ⟨index.val, low⟩
    · have outside : ∀ selected,
          ((resultWord within port).bit selected).wire ≠
            ((resultWord (Nat.le_refl capacity) port).bit index).wire := by
        intro selected same
        have fullSame : ((resultWord (Nat.le_refl capacity) port).bit
            (Frame.Field.index within selected)).wire =
              ((resultWord (Nat.le_refl capacity) port).bit index).wire := same
        have indices := resultWord_distinct (Nat.le_refl capacity) port fullSame
        have values := congrArg Fin.val indices
        change selected.val = index.val at values
        exact low (values ▸ selected.isLt)
      rw [resultSetConstant_observed _ _ _ outside, full_get, zero]
      change (0 : Nat).testBit index.val = value.val.testBit index.val
      exact (Nat.zero_testBit _).trans
        (Nat.testBit_lt_two_pow (value.isLt.trans_le
          (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt low)))).symm
  · intro observed outside
    exact resultSetConstant_observed (resultWord within port) value observed
      (fun index => outside (Frame.Field.index within index)) state

/-- The low-field X layer produces the same complete blank, including every high capacity bit. -/
lemma step_blank (x y : Fin (2 ^ fieldWidth)) (flags : Frame.Controls)
    (suffix : Address × Extra capacity) :
    step within x y (Inversion.Normal.Readout.blank capacity 0 0 flags, suffix) =
      (Inversion.Normal.Readout.blank capacity (extend within x) (extend within y) flags,
        suffix) := by
  let initial : Raw capacity := (Inversion.Normal.Readout.blank capacity 0 0 flags, suffix)
  have zeroX : WordPort.work2.value initial.1 = 0 :=
    Inversion.Normal.Readout.blank_work2 capacity 0 0 flags
  have zeroY : WordPort.numerator.value initial.1 = 0 := rfl
  have actual := step_eq_setWords within x y initial
    (low_get_zero within .work2 initial zeroX) (low_get_zero within .numerator initial zeroY)
  have yFull := set_field_zero within .numerator y initial zeroY
  have yBlank : resultSetConstant (resultWord within .numerator) y initial =
      (Inversion.Normal.Readout.blank capacity 0 (extend within y) flags, suffix) := by
    exact yFull.trans
      ((Inversion.Normal.Readout.window_setWord .numerator (extend within y)
        initial.1 suffix).trans
          (congrArg (fun state : Frame.Raw capacity => (state, suffix))
            (blank_setNumerator 0 0 (extend within y) flags)))
  have xFull := set_field_zero within .work2 x
    (Inversion.Normal.Readout.blank capacity 0 (extend within y) flags, suffix)
    (Inversion.Normal.Readout.blank_work2 capacity 0 (extend within y) flags)
  have xBlank := xFull.trans
    ((Inversion.Normal.Readout.window_setWord .work2 (extend within x)
      (Inversion.Normal.Readout.blank capacity 0 (extend within y) flags) suffix).trans
        (congrArg (fun state : Frame.Raw capacity => (state, suffix))
          (Inversion.Normal.Readout.blank_setX 0 (extend within x) (extend within y) flags)))
  exact actual.trans ((congrArg (resultSetConstant (resultWord within .work2) x) yBlank).trans
    xBlank)

variable {Prefix : Type} (leadingEncoding : BinaryLabelEncoding Prefix)

/-- The same complete prefix accompanies the real low-coordinate loading action. -/
lemma prefixed_step_blank (x y : Fin (2 ^ fieldWidth)) (saved : Prefix)
    (flags : Frame.Controls) (suffix : Address × Extra capacity) :
    Word.xorConstantStep (prefixedWord within leadingEncoding)
      (Gate.ClassicalMask.WordPair.constant x y)
        (saved, (Inversion.Normal.Readout.blank capacity 0 0 flags, suffix)) =
      (saved, (Inversion.Normal.Readout.blank capacity (extend within x) (extend within y) flags,
        suffix)) := by
  rw [prefixed_step, step_blank]

variable {ctx : RuntimeCtx .quantum}
  (physical : QubitLayout (BinaryLabelEncoding.prod leadingEncoding (encoding capacity)).width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)

/-- A complete prefixed label, transported by the actual ordered physical wire equality. -/
def basis (state : Prefix × Raw capacity) : ctx.register.Index :=
  basisOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
    (physical.basisEquiv.symm
      ((BinaryLabelEncoding.prod leadingEncoding (encoding capacity)).encode state))

/-- The full column of the paid operator uses the actual Store values and fixes the prefix. -/
lemma operator_blank (x y : CInputRef ctx (.unsignedWord fieldWidth)) (store : Store ctx)
    (environment : OracleModel.empty.Interpretation) (saved : Prefix)
    (flags : Frame.Controls) (suffix : Address × Extra capacity) :
    (Gate.ClassicalMask.WordPair.operator physical (prefixedWord within leadingEncoding) sameWires
      (prefixedWord_distinct within leadingEncoding) x y store environment).applyVec
        (NormalizedVector.ket (basis leadingEncoding physical sameWires
          (saved, (Inversion.Normal.Readout.blank capacity 0 0 flags, suffix)))).vec =
      (NormalizedVector.ket (basis leadingEncoding physical sameWires
        (saved, (Inversion.Normal.Readout.blank capacity
          (extend within (Gate.ClassicalMask.WordPair.value x store))
          (extend within (Gate.ClassicalMask.WordPair.value y store)) flags, suffix)))).vec := by
  have native := wordXProgram_realizes physical .empty (prefixedWord within leadingEncoding)
    (prefixedWord_distinct within leadingEncoding)
    (Gate.ClassicalMask.WordPair.constant (Gate.ClassicalMask.WordPair.value x store)
      (Gate.ClassicalMask.WordPair.value y store)) environment
  have actual := UnitaryCircuit.Realizes.equalWires_apply_encoded_ket ctx.quantumLayout
    sameWires native (saved, (Inversion.Normal.Readout.blank capacity 0 0 flags, suffix))
  simpa only [Gate.ClassicalMask.WordPair.operator, basis, prefixed_step_blank] using actual

end

end Fields

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Initialization
