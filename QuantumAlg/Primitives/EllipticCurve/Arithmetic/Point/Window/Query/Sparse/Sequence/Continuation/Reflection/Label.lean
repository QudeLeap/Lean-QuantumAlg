/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Reflection.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Finish.Arithmetic
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Normal.Label
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Control.Word
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Word
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Reflection.Sparse.Target

/-!
# Complete numerical labels after the real second normal toggle and reflection

The original Enable/Normal.inverse/Reflection/Enable instructions act on
the same finite input. The final Enable really clears its original live
bit. Both sectors of the original N and W remain admitted; X alone is
reflected and every other complete coordinate is transported explicitly.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx)

/-- The original digit and nonzero X determine the actual second normal-toggle bit. -/
def reflectionOutputNormal (data : Finish.WordInputs params capacity) : Bool :=
  data.flags.2.1 ^^
    (Control.digitEnabled capacity physical.stream physical.width physical.widthBound
      (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
        data.input data.numerator data.flags data.address) && !decide (data.input = 0))

/-- This is the complete finite X word of the actual reflected label, before the final E clear. -/
def reflectionStepWord (data : Finish.WordInputs params capacity) : Fin (2 ^ capacity) :=
  Frame.work2 (Reflection.Sparse.step params physical.within (Chain.Normal.step capacity
    (Enable.step capacity physical.stream physical.width physical.widthBound
      (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
        data.input data.numerator data.flags data.address)))).1

private lemma controlled_reflection_word_setter (state : Raw capacity) :
    controlledReflectionStep physical state =
      resultSetConstant (resultWord (Nat.le_refl capacity) .work2)
        (Frame.work2 (Reflection.Sparse.step params physical.within (Chain.Normal.step capacity
          (Enable.step capacity physical.stream physical.width physical.widthBound state))).1)
        (Enable.step capacity physical.stream physical.width physical.widthBound
          (Chain.Normal.step capacity
            (Enable.step capacity physical.stream physical.width physical.widthBound state))) := by
  have setter := Reflection.Sparse.step_full_setter params physical.within
    (Chain.Normal.step capacity
      (Enable.step capacity physical.stream physical.width physical.widthBound state))
  exact (congrArg (Enable.step capacity physical.stream physical.width physical.widthBound)
    setter).trans (Control.toggle_set_payload capacity
      (Call.Phase.Enable.capacity_pos params physical.within) .work2 physical.stream physical.width
      physical.widthBound _ _)

private lemma controlled_normal_seeded (data : Finish.WordInputs params capacity) :
    Enable.step capacity physical.stream physical.width physical.widthBound
        (Chain.Normal.step capacity
          (Enable.step capacity physical.stream physical.width physical.widthBound
            (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
              data.input data.numerator data.flags data.address))) =
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
        data.input data.numerator
        (data.flags.1, (reflectionOutputNormal physical data, data.flags.2.2)) data.address := by
  have normalized := Normal.step_enabled_seed (Arithmetic.Sparse.modulus params) capacity
    data.seedWithin data.input data.numerator data.flags data.address physical.stream
    physical.width physical.widthBound
  exact (congrArg (Enable.step capacity physical.stream physical.width physical.widthBound)
    normalized).trans (Enable.step_step capacity physical.stream physical.width
      physical.widthBound _)

/-- The final native clear restores the full seeded shape after the real X update. -/
lemma controlledReflectionStep_seeded (data : Finish.WordInputs params capacity) :
    controlledReflectionStep physical
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
          data.input data.numerator data.flags data.address) =
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
        (reflectionStepWord physical data) data.numerator
        (data.flags.1, (reflectionOutputNormal physical data, data.flags.2.2)) data.address := by
  have setter := controlled_reflection_word_setter physical
    (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
      data.input data.numerator data.flags data.address)
  have cleared := controlled_normal_seeded physical data
  have transported := congrArg
    (fun value : Raw capacity => resultSetConstant (resultWord (Nat.le_refl capacity) .work2)
      (reflectionStepWord physical data) value) cleared
  exact (setter.trans transported).trans
    (Inversion.Normal.Readout.seeded_window_setWork2 (Arithmetic.Sparse.modulus params) capacity
      data.seedWithin data.input data.numerator
      (data.flags.1, (reflectionOutputNormal physical data, data.flags.2.2))
      (reflectionStepWord physical data) (data.address, 0))

/-- The actual normal-toggle and Enable preparation retain the original complete X word. -/
private lemma reflection_toggled_input (data : Finish.WordInputs params capacity) :
    Frame.work2 (Chain.Normal.step capacity
      (Enable.step capacity physical.stream physical.width physical.widthBound
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
          data.input data.numerator data.flags data.address))).1 = data.input := by
  let flags : Frame.Controls :=
    (data.flags.1, (reflectionOutputNormal physical data, data.flags.2.2))
  have normalized := Normal.step_enabled_seed (Arithmetic.Sparse.modulus params) capacity
    data.seedWithin data.input data.numerator data.flags data.address physical.stream
    physical.width physical.widthBound
  have read := congrArg (fun state : Raw capacity => Frame.work2 state.1) normalized
  have retained := Enable.step_word_of_disjoint capacity physical.stream physical.width
    physical.widthBound .work2 (fun index => Control.enable_payload_ne capacity
      (Call.Phase.Enable.capacity_pos params physical.within) .work2 index)
    (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
      data.input data.numerator flags data.address)
  exact read.trans (retained.trans
    (Inversion.Normal.Readout.seeded_work2 (Arithmetic.Sparse.modulus params)
      capacity data.seedWithin data.input data.numerator flags))

private lemma reflection_toggled_flag (data : Finish.WordInputs params capacity) :
    (Enable.outputBit capacity).get (Chain.Normal.step capacity
      (Enable.step capacity physical.stream physical.width physical.widthBound
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
          data.input data.numerator data.flags data.address))) =
      Control.digitEnabled capacity physical.stream physical.width physical.widthBound
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
          data.input data.numerator data.flags data.address) := by
  have clean : (Enable.outputBit capacity).get
      (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
        data.input data.numerator data.flags data.address) = false :=
    Enable.outputBit_clean capacity _
      ⟨Inversion.Normal.Readout.seeded_cleanPool (Arithmetic.Sparse.modulus params) capacity
        data.seedWithin data.input data.numerator data.flags, rfl⟩
  exact (Chain.Normal.step_flag capacity _).trans
    (Enable.step_output_of_zero capacity physical.stream physical.width physical.widthBound _ clean)

private lemma reflection_value_of_reads {modulus actual original : Nat} {enabled selected : Bool}
    (flag : enabled = selected) (read : actual = original) :
    (if enabled then modulus - 1 - actual else actual) =
      (if selected then modulus - 1 - original else original) :=
  congrArg₂ (fun (control : Bool) (value : Nat) =>
    if control then modulus - 1 - value else value) flag read

/-- The same original digit controls the exact p-minus-one-minus-X output value. -/
lemma reflectionStepWord_value (data : Finish.WordInputs params capacity) :
    (reflectionStepWord physical data).val =
      if Control.digitEnabled capacity physical.stream physical.width physical.widthBound
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
          data.input data.numerator data.flags data.address)
      then Arithmetic.Sparse.modulus params - 1 - data.input.val else data.input.val := by
  have read := reflection_toggled_input physical data
  have flag := reflection_toggled_flag physical data
  have actual := Reflection.Sparse.step_target_value params physical.within
    (Chain.Normal.step capacity
      (Enable.step capacity physical.stream physical.width physical.widthBound
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
          data.input data.numerator data.flags data.address)))
    ((congrArg (fun value : Fin (2 ^ capacity) => value.val) read).trans_lt data.inputBound)
  exact actual.trans (reflection_value_of_reads flag
    (congrArg (fun value : Fin (2 ^ capacity) => value.val) read))

/-- The same finite reflection output remains in the original modulus domain. -/
lemma reflectionStepWord_lt (data : Finish.WordInputs params capacity) :
    (reflectionStepWord physical data).val < Arithmetic.Sparse.modulus params := by
  rw [reflectionStepWord_value]
  split_ifs
  · exact (Nat.sub_le _ _).trans_lt
      (Nat.sub_lt (Arithmetic.Sparse.modulus_positive params) (by decide))
  · exact data.inputBound

/-- The actual complete reflection output internally supplies the next query's finite input. -/
def reflectionOutputInput (data : Finish.WordInputs params capacity) :
    Finish.WordInputs params capacity :=
  { input := reflectionStepWord physical data
    numerator := data.numerator
    flags := (data.flags.1, (reflectionOutputNormal physical data, data.flags.2.2))
    address := data.address
    seedWithin := data.seedWithin
    inputBound := reflectionStepWord_lt physical data
    numeratorBound := data.numeratorBound }

/-- The finite reflection output record is exactly the complete actual output label. -/
lemma reflectionOutputInput_label (data : Finish.WordInputs params capacity) :
    let output := reflectionOutputInput physical data
    controlledReflectionStep physical
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
          data.input data.numerator data.flags data.address) =
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity output.seedWithin output.input
        output.numerator output.flags output.address :=
  controlledReflectionStep_seeded physical data

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
