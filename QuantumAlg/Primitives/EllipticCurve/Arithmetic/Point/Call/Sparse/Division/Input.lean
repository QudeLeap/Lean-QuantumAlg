/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports.Field.Bounds
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout.Save
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Save.Inactive
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Control.Word
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Seeded
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Parameters

/-! # Common field and control data for the sparse save and its feedback phase -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse.Division

noncomputable section

open EncodedBit (cnotStep Word)
open EncodedBit.WindowLookup (resultSetConstant resultSetConstant_observed)

private lemma point_ne {capacity : Nat} (left right : EncodedBit (Frame.encoding capacity))
    (different : left.wire ≠ right.wire) :
    (Window.pointBit capacity left).wire ≠ (Window.pointBit capacity right).wire := by
  intro same
  apply different
  apply Fin.ext
  simpa only [Window.pointBit_wire] using
    congrArg (fun wire : Fin (Window.encoding capacity).width => wire.val) same

private lemma normal_arithmetic_ne (capacity : Nat) (index : Fin 3) :
    (Frame.normalBit capacity).wire ≠ (arithmeticFlag capacity index).wire := by
  intro same
  have positions := congrArg Fin.val same
  rw [Frame.normalBit_wire, arithmeticFlag_wire] at positions
  have scanWidth := MAU.Inversion.SharedEEA.Scanned.encoding_width capacity
  have sourceWidth := MAU.Inversion.SharedEEA.encoding_width capacity
  unfold NumberTheory.SharedEEA.ScanMetadata.poolWidth
    NumberTheory.SharedEEA.ScanMetadata.addressWidth at scanWidth
  unfold arithmeticFlagIndex NumberTheory.SharedEEA.ScanMetadata.addressWidth at positions
  split_ifs at positions <;> omega

private lemma restore_word (capacity : Nat) (positive : 0 < capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : Window.Raw capacity) (port : WordPort) :
    port.value (Window.Control.restoreStep capacity stream width bounded state).1 =
      port.value state.1 := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  have actual := Window.Control.restore_other capacity stream width bounded
    (Window.pointBit capacity (port.bit capacity index))
    (Phase.Enable.window_word_ne capacity positive port index)
    (point_ne _ _ (Save.Inactive.normal_word_ne capacity port index)) state
  exact (WordPort.bit_get capacity port index _).symm.trans
    (actual.trans (WordPort.bit_get capacity port index _))

private lemma restore_arithmetic (capacity : Nat) (positive : 0 < capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : Window.Raw capacity) (index : Fin 3) :
    (arithmeticFlag capacity index).get
        (Window.Control.restoreStep capacity stream width bounded state).1 =
      (arithmeticFlag capacity index).get state.1 := by
  apply Window.Control.restore_other capacity stream width bounded
    (Window.pointBit capacity (arithmeticFlag capacity index))
  · rw [← Phase.Enable.window_flag capacity positive]
    exact point_ne _ _ (Phase.Enable.arithmeticFlag_ne capacity positive index)
  · exact point_ne _ _ (normal_arithmetic_ne capacity index)

/-- Truncation of a fitted field element reads its full original natural value. -/
private lemma fieldValue_of_word {capacity : Nat} (params : Arithmetic.Sparse.Parameters)
    (port : WordPort) (state : Frame.Raw capacity) (word : Fin (2 ^ capacity))
    (read : port.value state = word) (fits : word.val < Arithmetic.Sparse.modulus params) :
    (port.fieldValue (Arithmetic.Sparse.width params) state).val = word.val :=
  (WordPort.fieldValue_val_of_lt _ port state (by
    rw [read]
    exact fits.trans (Arithmetic.Sparse.modulus_lt_capacity params))).trans (congrArg Fin.val read)

/-- Saving A changes neither the numerator nor the internal control bit. -/
private lemma saved_payload {capacity : Nat} (value : Fin (2 ^ capacity))
    (state : Frame.Raw capacity) :
    (Frame.numerator (Inversion.Call.withSavedWord value state),
      (Inversion.Call.withSavedWord value state).1.1.1.control) =
        (Frame.numerator state, state.1.1.1.control) := by
  unfold Inversion.Call.withSavedWord resultSetConstant EncodedBit.Word.xorConstantStep
  apply EncodedBit.GateSpec.stepList_preserves_of_targetFlipPreserves
    (project := fun point : Frame.Raw capacity => (Frame.numerator point, point.1.1.1.control))
  intro gate member
  rw [EncodedBit.Word.xorConstantGates] at member
  obtain ⟨index, _, rfl⟩ := List.mem_map.mp member
  intro original
  rfl

private lemma saved_numerator {capacity : Nat} (value : Fin (2 ^ capacity))
    (state : Frame.Raw capacity) :
    Frame.numerator (Inversion.Call.withSavedWord value state) = Frame.numerator state :=
  congrArg Prod.fst (saved_payload value state)

private lemma saved_control {capacity : Nat} (value : Fin (2 ^ capacity))
    (state : Frame.Raw capacity) :
    (Inversion.Call.withSavedWord value state).1.1.1.control = state.1.1.1.control :=
  congrArg Prod.snd (saved_payload value state)

/-- Both the control bit and each arithmetic flag lie outside the two modified words. -/
private lemma saved_observed {capacity : Nat} (value : Fin (2 ^ capacity))
    (frame : Frame.Raw capacity) (bit : EncodedBit (Frame.encoding capacity))
    (outside : ∀ (port : WordPort) (i : Fin capacity),
      (port.bit capacity i).wire ≠ bit.wire) :
    bit.get (Inversion.Call.withNumerator (Inversion.Call.withSavedWord value frame) 0) =
      bit.get frame := by
  rw [← Inversion.Call.numeratorOutcome_eq]
  exact (resultSetConstant_observed
    (⟨Frame.numeratorBit capacity⟩ : Word (Frame.encoding capacity) capacity)
    0 bit (outside .numerator) _).trans
    (resultSetConstant_observed
      (⟨WordPort.work1.bit capacity⟩ : Word (Frame.encoding capacity) capacity)
      value bit (outside .work1) frame)

private lemma saved_flags {capacity : Nat} (value : Fin (2 ^ capacity))
    (frame : Frame.Raw capacity)
    (flags : ∀ i, (arithmeticFlag capacity i).get frame = false) :
    ∀ i, (arithmeticFlag capacity i).get
      (Inversion.Call.withNumerator (Inversion.Call.withSavedWord value frame) 0) = false := by
  intro i
  exact (saved_observed value frame (arithmeticFlag capacity i)
    (fun port b => word_flag_disjoint capacity port b i)).trans (flags i)

/-- Only original ordinary arithmetic values and their independent residue-domain conditions. -/
structure OrdinaryInput (params : Arithmetic.Sparse.Parameters) (capacity : Nat) where
  within : Arithmetic.Sparse.width params ≤ capacity
  input : Fin (2 ^ capacity)
  numerator : Fin (2 ^ capacity)
  flags : Frame.Controls
  positive : 0 < input.val
  bounded : input.val < Arithmetic.Sparse.modulus params
  numeratorBound : numerator.val < Arithmetic.Sparse.modulus params
  coprime : Nat.Coprime input.val (Arithmetic.Sparse.modulus params)

namespace OrdinaryInput

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
  (data : OrdinaryInput params capacity)

include data in
lemma capacity_pos : 0 < capacity := Phase.Enable.capacity_pos params data.within

include data in
lemma intrinsicWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity :=
  (Nat.size_le.mpr (Arithmetic.Sparse.modulus_lt_capacity params)).trans data.within

include data in
lemma nontrivial : 1 < Arithmetic.Sparse.modulus params := by
  have positive := data.positive
  have bounded := data.bounded
  omega

lemma low_value : (Frame.Field.lowWord (Arithmetic.Sparse.modulus params).size data.input).val =
    data.input.val := Inversion.Normal.Readout.input_lowWord_val data.input data.bounded

lemma low_positive :
    0 < (Frame.Field.lowWord (Arithmetic.Sparse.modulus params).size data.input).val := by
  rw [data.low_value]
  exact data.positive

lemma low_bounded :
    (Frame.Field.lowWord (Arithmetic.Sparse.modulus params).size data.input).val <
      Arithmetic.Sparse.modulus params := by
  rw [data.low_value]
  exact data.bounded

lemma low_coprime : Nat.Coprime
    (Frame.Field.lowWord (Arithmetic.Sparse.modulus params).size data.input).val
    (Arithmetic.Sparse.modulus params) := by
  rw [data.low_value]
  exact data.coprime

/-- The original genuine seed uses the same input values and physical control tuple. -/
def seed : Frame.Raw capacity :=
  Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity data.intrinsicWithin
    data.input data.numerator data.flags

variable (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
  (tail : Window.Address × Window.Extra capacity)

private lemma digit_flags (capacity : Nat) (stream : Fin 2) (width : Nat)
    (bounded : width ≤ 15) (first second : Frame.Raw capacity) (same : first.2 = second.2)
    (tail : Window.Address × Window.Extra capacity) :
    Window.Control.digitEnabled capacity stream width bounded (first, tail) =
      Window.Control.digitEnabled capacity stream width bounded (second, tail) := by
  have reads : ∀ index : Fin (width + 1),
      (Window.digitBit capacity stream width bounded index).get (first, tail) =
        (Window.digitBit capacity stream width bounded index).get (second, tail) := by
    intro index
    rcases first with ⟨firstCore, firstFlags⟩
    rcases second with ⟨secondCore, secondFlags⟩
    cases same
    refine Fin.cases ?_ (fun _ => ?_) index
    · change (Window.streamBit capacity stream).get ((firstCore, firstFlags), tail) =
        (Window.streamBit capacity stream).get ((secondCore, firstFlags), tail)
      unfold Window.streamBit
      split_ifs <;> rfl
    · rfl
  unfold Window.Control.digitEnabled
  simp only [reads]

/-- Both the forward and recovered frames carry a clean address and the original controls. -/
private lemma enabled_at_clean_address (state : Frame.Raw capacity)
    (address : ∀ index : Fin (NumberTheory.SharedEEA.ScanMetadata.addressWidth capacity),
      (Frame.scanBit capacity (MAU.Inversion.SharedEEA.Scanned.addressBit capacity index)).get
        state = false)
    (flags : state.2 = data.flags)
    (selected : Window.Control.digitEnabled capacity stream width bounded
      (data.seed, tail) = true) :
    (Phase.Enable.flag capacity data.capacity_pos).get
      (Window.Control.restoreStep capacity stream width bounded (state, tail)).1 = true := by
  have absent : (Window.Enable.outputBit capacity).get (state, tail) = false := by
    rw [← Phase.Enable.window_flag capacity data.capacity_pos]
    exact address ⟨1, by
      change 1 < capacity.size + 1
      exact Nat.succ_lt_succ (Nat.size_pos.mpr data.capacity_pos)⟩
  have actual := Window.Control.restore_flag capacity stream width bounded (state, tail) absent
  have same : state.2 = data.seed.2 :=
    flags.trans (Inversion.Normal.Readout.seeded_flags (Arithmetic.Sparse.modulus params)
      capacity data.intrinsicWithin data.input data.numerator data.flags).symm
  rw [← Phase.Enable.window_flag capacity data.capacity_pos] at actual
  exact actual.trans ((digit_flags capacity stream width bounded state data.seed same tail).trans
    selected)

end OrdinaryInput

namespace Inactive

variable {capacity : Nat} (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
  (state : Window.Raw capacity)

private lemma control_steps
    (enable : (Window.Enable.outputBit capacity).get state = false)
    (digit : Window.Control.digitEnabled capacity stream width bounded state = false) :
    Window.Control.prepareStep capacity stream width bounded state = state ∧
      Window.Control.restoreStep capacity stream width bounded state = state := by
  have zero : ∀ index,
      (Window.digitBit capacity stream width bounded index).get state = false := by
    by_contra nonzero
    have decision := decide_eq_false nonzero
    change (!decide _) = false at digit
    rw [decision] at digit
    contradiction
  have toggle : Window.Enable.step capacity stream width bounded state = state :=
    ite_eq_left zero
  have copy : Window.Control.copyStep capacity state = state := by
    simp only [Window.Control.copyStep, cnotStep, enable, Bool.false_eq_true, ↓reduceIte]
  constructor
  · change Window.Enable.step capacity stream width bounded
      (Window.Control.copyStep capacity state) = state
    rw [copy, toggle]
  · change Window.Control.copyStep capacity
      (Window.Enable.step capacity stream width bounded state) = state
    rw [toggle, copy]

end Inactive

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse.Division
