/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Save.Sparse.Selected
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout.Save
import all QuantumAlg.Components.Encoded.BitGates.StateEquality
import all QuantumAlg.Components.Encoded.BitGates.BitEquality
import all QuantumAlg.Util.NumberTheory.SharedEEA.CanonicalInverse

/-!
# Independent quotient and complete actual sparse-save label

The mathematical target is the canonical residue numerator times inverse
denominator. The source inverse is identified with that independent value.
The real selected sparse save changes exactly the full physical A word:
every other bit, including the entire intrinsic history and unused capacity,
is retained. Its inactive branch keeps arbitrary complete X and Y values.
These are semantic values of the original native program, not free classical
computations added to its constructor.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse.Division

noncomputable section

open EncodedBit EncodedBit.WindowLookup

variable (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
  (within : Arithmetic.Sparse.width params ≤ capacity)

/-- The independent canonical modular quotient in the original complete physical word. -/
def quotient (input numerator : Fin (2 ^ capacity)) : Fin (2 ^ capacity) := by
  let : NeZero (Arithmetic.Sparse.modulus params) :=
    ⟨Nat.ne_of_gt (Arithmetic.Sparse.modulus_positive params)⟩
  exact ⟨((numerator.val : ZMod (Arithmetic.Sparse.modulus params)) *
    (input.val : ZMod (Arithmetic.Sparse.modulus params))⁻¹).val,
    (ZMod.val_lt _).trans ((Arithmetic.Sparse.modulus_lt_capacity params).trans_le
      (Nat.pow_le_pow_right (by decide) within))⟩

/-- The actual full EEA readout has exactly the independent canonical inverse value. -/
lemma inverse_value (modulus capacity : Nat) (fits : modulus.size ≤ capacity)
    (input : Fin (2 ^ capacity))
    (positive : 0 < (Frame.Field.lowWord modulus.size input).val)
    (bounded : (Frame.Field.lowWord modulus.size input).val < modulus)
    (coprime : Nat.Coprime (Frame.Field.lowWord modulus.size input).val modulus)
    (fullBounded : input.val < modulus) :
    (Inversion.Normal.Readout.extendedInverse modulus capacity fits input positive bounded).val =
      ((input.val : ZMod modulus)⁻¹).val := by
  have actual := congrArg Fin.val
    (NumberTheory.SharedEEA.CanonicalInverse.source_eq_word modulus
      (Frame.Field.lowWord modulus.size input).val coprime positive bounded)
  change (Inversion.Normal.Readout.extendedInverse modulus capacity fits
    input positive bounded).val =
      (((Frame.Field.lowWord modulus.size input).val : ZMod modulus)⁻¹).val at actual
  rw [Inversion.Normal.Readout.input_lowWord_val input fullBounded] at actual
  exact actual

variable (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (selector : Save.Inactive.Selected.Selector capacity)
  (outside : selector.bit.wire ∉
    Set.range (Placement.subsystem within Save.Sparse.Selected.ports).wires)

private lemma save_label_of_word (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : Save.Sparse.Selected.FlagsClean state)
    (canonical : selector.bit.get state = true →
      Arithmetic.Sparse.Canonical params (Save.Sparse.Selected.source params state))
    (value : Fin (2 ^ capacity))
    (actual : Frame.work1 (Save.Sparse.Selected.step params within odd selector outside state) =
      value) :
    Save.Sparse.Selected.step params within odd selector outside state =
      Inversion.Call.withSavedWord value state := by
  apply state_eq_of_get_eq (Frame.encoding_surjective capacity)
  intro observed
  by_cases target : ∃ index, (Frame.work1Bit capacity index).wire = observed.wire
  · obtain ⟨index, wire⟩ := target
    rw [← eq_of_wire_eq (Frame.work1Bit capacity index) observed wire]
    have reading := congrArg (fun word : Fin (2 ^ capacity) => word.val.testBit index.val) actual
    exact (Frame.work1Bit_get capacity index _).trans (reading.trans
      (resultSetConstant_get
        (⟨WordPort.work1.bit capacity⟩ : Word (Frame.encoding capacity) capacity)
        (WordPort.bit_index_injective capacity .work1) value state index).symm)
  · have nonA : ∀ index, (Frame.work1Bit capacity index).wire ≠ observed.wire :=
      fun index same => target ⟨index, same⟩
    exact (Save.Sparse.Selected.step_other params within odd selector outside
      state clean flags canonical observed nonA).trans
      (resultSetConstant_observed
        (⟨WordPort.work1.bit capacity⟩ : Word (Frame.encoding capacity) capacity)
        value observed nonA state).symm

/-- The true-selector save retains the complete label outside the actual full saved product. -/
lemma save_active_label (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : Save.Sparse.Selected.FlagsClean state)
    (canonical : Arithmetic.Sparse.Canonical params (Save.Sparse.Selected.source params state))
    (selected : selector.bit.get state = true) :
    Save.Sparse.Selected.step params within odd selector outside state =
      Inversion.Call.withSavedWord (Save.Sparse.Selected.extendedProduct params within state)
        state :=
  save_label_of_word params within odd selector outside state clean flags (fun _ => canonical) _
    (Save.Sparse.Selected.step_active_full params within odd selector outside
      state clean flags canonical selected)

/-- Every inactive X/Y, including dirty high payload bits, keeps its complete original label. -/
lemma save_inactive_label (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : Save.Sparse.Selected.FlagsClean state) (disabled : selector.bit.get state = false) :
    Save.Sparse.Selected.step params within odd selector outside state =
      Inversion.Call.withSavedWord (Frame.numerator state) state := by
  apply save_label_of_word params within odd selector outside state clean flags
    (fun selected => by rw [disabled] at selected; contradiction)
  exact Save.Sparse.Selected.step_inactive_full params within odd selector outside
    state clean flags disabled

/-- Actual source and multiplier reads identify the real saved product with the quotient. -/
lemma saved_product_quotient (state : Frame.Raw capacity)
    (input numerator : Fin (2 ^ capacity))
    (sourceValue : (Save.Sparse.Selected.source params state).val =
      ((input.val : ZMod (Arithmetic.Sparse.modulus params))⁻¹).val)
    (multiplierValue : (Save.Sparse.Selected.multiplier params state).val = numerator.val)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params) :
    Save.Sparse.Selected.extendedProduct params within state =
      quotient params within input numerator := by
  let : NeZero (Arithmetic.Sparse.modulus params) :=
    ⟨Nat.ne_of_gt (Arithmetic.Sparse.modulus_positive params)⟩
  apply Fin.ext
  change ((Save.Sparse.Selected.multiplier params state).val *
    (Save.Sparse.Selected.source params state).val) % Arithmetic.Sparse.modulus params = _
  rw [sourceValue, multiplierValue]
  change _ = ((numerator.val : ZMod (Arithmetic.Sparse.modulus params)) *
    (input.val : ZMod (Arithmetic.Sparse.modulus params))⁻¹).val
  rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt numeratorBound]

/-- The true native save has a complete numerical label, not just a correct low-word read. -/
lemma save_quotient_label (state : Frame.Raw capacity) (clean : Frame.work1 state = 0)
    (flags : Save.Sparse.Selected.FlagsClean state) (selected : selector.bit.get state = true)
    (input numerator : Fin (2 ^ capacity))
    (sourceValue : (Save.Sparse.Selected.source params state).val =
      ((input.val : ZMod (Arithmetic.Sparse.modulus params))⁻¹).val)
    (multiplierValue : (Save.Sparse.Selected.multiplier params state).val = numerator.val)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params) :
    Save.Sparse.Selected.step params within odd selector outside state =
      Inversion.Call.withSavedWord (quotient params within input numerator) state := by
  let : NeZero (Arithmetic.Sparse.modulus params) :=
    ⟨Nat.ne_of_gt (Arithmetic.Sparse.modulus_positive params)⟩
  have canonical : Arithmetic.Sparse.Canonical params
      (Save.Sparse.Selected.source params state) := by
    change (Save.Sparse.Selected.source params state).val < Arithmetic.Sparse.modulus params
    rw [sourceValue]
    exact ZMod.val_lt _
  rw [save_active_label params within odd selector outside state clean flags canonical selected,
    saved_product_quotient params within state input numerator sourceValue multiplierValue
      numeratorBound]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse.Division
