/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Density
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Restoration
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Flags
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Pool
import all QuantumAlg.Primitives.EllipticCurve.PointAddition.Mathematics
import all QuantumAlg.Util.Classical.EllipticCurve
import all QuantumAlg.Util.ExceptionalOffsetAveraging

/-! # Actual sparse numerical domain -/

/-! # The original complete admissible branch generates the ordinary quotient domain. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit ClassicalAlgorithms.EllipticCurve
noncomputable section

lemma original_good_coordinate_domain {capacity : Nat} (curve : CurveSpec capacity)
    {Branch : Type} (count : Nat) (selection : Branch → Fin count → Bool)
    (addend : Fin count → curve.curve.GroupPoint) (offset : curve.curve.GroupPoint)
    (branch : Branch)
    (good : ExceptionalOffsetAveraging.Admissible count selection addend offset branch)
    (step : Fin count) (active : selection branch step = true)
    (first selectedPoint : AffinePoint curve.curve)
    (prefixValue : first.toGroupPoint = offset *
      ExceptionalOffsetAveraging.prefixMultiplier count selection addend branch step.val)
    (rowValue : selectedPoint.toGroupPoint = addend step) :
    0 < (first.x - selectedPoint.x).val ∧
      (first.x - selectedPoint.x).val < curve.field.modulus ∧
      Nat.Coprime (first.x - selectedPoint.x).val curve.field.modulus := by
  let : Fact curve.field.modulus.Prime := ⟨curve.curve.prime⟩
  have excluded := good step active
  have different : first ≠ selectedPoint := by
    intro same
    exact excluded.1 (prefixValue.symm.trans
      ((congrArg AffinePoint.toGroupPoint same).trans rowValue))
  have negated : (AffinePoint.negate selectedPoint).toGroupPoint =
      selectedPoint.toGroupPoint⁻¹ :=
    congrArg (fun point : curve.curve.MathlibPoint => (⟨point⟩ : GroupPoint curve.curve))
      (AffinePoint.negate_toMathlib selectedPoint)
  have opposite : first ≠ AffinePoint.negate selectedPoint := by
    intro same
    exact excluded.2 (prefixValue.symm.trans
      ((congrArg AffinePoint.toGroupPoint same).trans
        (negated.trans (congrArg Inv.inv rowValue))))
  have xDifferent := genericAddDomain_of_ne_of_ne_negate curve.curve first selectedPoint
    different opposite
  have nonzero : (first.x - selectedPoint.x).val ≠ 0 := by
    intro zero
    exact xDifferent (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp zero))
  have bounded := ZMod.val_lt (first.x - selectedPoint.x)
  exact ⟨Nat.pos_of_ne_zero nonzero, bounded,
    (Nat.coprime_of_lt_prime nonzero bounded curve.curve.prime).symm⟩

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

/-! # Actual paid enable produces the original ordinary sparse-division input on good branches. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit ClassicalAlgorithms.EllipticCurve
noncomputable section

lemma enabled_seed_restore (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (control work : Bool) (address : Address)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (selected : Control.digitEnabled capacity stream width bounded
      (Inversion.Normal.Readout.seeded modulus capacity within input numerator
        (control, (false, work)), (address, 0)) = true) :
    Enable.step capacity stream width bounded
      (Inversion.Normal.Readout.seeded modulus capacity within input numerator
        (control, (false, work)), (address, 0)) =
      Control.restoreStep capacity stream width bounded
        (Inversion.Normal.Readout.seeded modulus capacity within input numerator
          (control, (true, work)), (address, 0)) := by
  have prepared : Control.prepareStep capacity stream width bounded
      (Enable.step capacity stream width bounded
        (Inversion.Normal.Readout.seeded modulus capacity within input numerator
          (control, (false, work)), (address, 0))) =
      (Inversion.Normal.Readout.seeded modulus capacity within input numerator
        (control, (true, work)), (address, 0)) := by
    rw [Control.prepare_after_enable capacity stream width bounded _
      ⟨Inversion.Normal.Readout.seeded_cleanPool modulus capacity within input numerator
        (control, (false, work)), rfl⟩]
    rw [ite_eq_left selected]
    change ((Frame.normalBit capacity).flip _, (address, 0)) = _
    rw [Inversion.Normal.Readout.seeded_normalFlip]
    rfl
  exact (Control.restore_prepare capacity stream width bounded _).symm.trans
    (congrArg (Control.restoreStep capacity stream width bounded) prepared)

lemma seeded_normal_digit (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (control work : Bool) (address : Address)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) :
    Control.digitEnabled capacity stream width bounded
      (Inversion.Normal.Readout.seeded modulus capacity within input numerator
        (control, (true, work)), (address, 0)) =
      Control.digitEnabled capacity stream width bounded
        (Inversion.Normal.Readout.seeded modulus capacity within input numerator
          (control, (false, work)), (address, 0)) := by
  have flipped := Inversion.Normal.Readout.seeded_normalFlip modulus capacity within
    input numerator (control, (false, work))
  have lifted := congrArg
    (fun point : Frame.Raw capacity => (point, (address, (0 : Extra capacity))))
    flipped
  change (Control.normalBit capacity).flip
    (Inversion.Normal.Readout.seeded modulus capacity within input numerator
      (control, (false, work)), (address, 0)) = _ at lifted
  refine (congrArg (Control.digitEnabled capacity stream width bounded) lifted.symm).trans ?_
  unfold Control.digitEnabled
  simp only [get_flip_of_wire_ne _ _ (Control.normal_digit_ne capacity stream width bounded _)]

lemma original_good_enabled_domain (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (curve : CurveSpec capacity) (sameModulus : Arithmetic.Sparse.modulus params =
      curve.field.modulus)
    {Branch : Type} (count : Nat) (selection : Branch → Fin count → Bool)
    (addend : Fin count → curve.curve.GroupPoint) (offset : curve.curve.GroupPoint)
    (branch : Branch)
    (good : ExceptionalOffsetAveraging.Admissible count selection addend offset branch)
    (step : Fin count) (active : selection branch step = true)
    (first selectedPoint : AffinePoint curve.curve)
    (prefixValue : first.toGroupPoint = offset *
      ExceptionalOffsetAveraging.prefixMultiplier count selection addend branch step.val)
    (rowValue : selectedPoint.toGroupPoint = addend step)
    (control work : Bool) (address : Address)
    (selected : Control.digitEnabled capacity physical.stream physical.width physical.widthBound
      (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
        physical.inversionWithin (coordinateWord curve (first.x - selectedPoint.x))
          (coordinateWord curve (first.y - selectedPoint.y))
          (control, (false, work)), (address, 0)) = true) :
    Call.Sparse.Division.numericalDomain physical
      (Enable.step capacity physical.stream physical.width physical.widthBound
        (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
          physical.inversionWithin (coordinateWord curve (first.x - selectedPoint.x))
            (coordinateWord curve (first.y - selectedPoint.y))
            (control, (false, work)), (address, 0))) := by
  have domain := original_good_coordinate_domain curve count selection addend offset branch
    good step active first selectedPoint prefixValue rowValue
  let data : Call.Sparse.Division.OrdinaryInput params capacity :=
    { within := physical.within
      input := coordinateWord curve (first.x - selectedPoint.x)
      numerator := coordinateWord curve (first.y - selectedPoint.y)
      flags := (control, (true, work))
      positive := domain.1
      bounded := by rw [sameModulus]; exact domain.2.1
      numeratorBound := by rw [sameModulus]; exact ZMod.val_lt _
      coprime := by rw [sameModulus]; exact domain.2.2 }
  apply Or.inl
  refine ⟨data, (address, 0), rfl, ?_, ?_⟩
  · exact (seeded_normal_digit _ _ _ _ _ control work address physical.stream physical.width
      physical.widthBound).trans selected
  · exact enabled_seed_restore _ _ _ _ _ control work address physical.stream physical.width
      physical.widthBound selected

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

/-! # Actual disabled digits supply the unchanged ordinary-call inactive sector internally. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit
noncomputable section

private lemma actual_enable_inactive_fixed (capacity : Nat) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (state : Raw capacity)
    (inactive : Control.digitEnabled capacity stream width bounded state = false) :
    Enable.step capacity stream width bounded state = state := by
  have zero : ∀ index, (digitBit capacity stream width bounded index).get state = false := by
    by_contra nonzero
    have decision := decide_eq_false nonzero
    change (!decide _) = false at inactive
    rw [decision] at inactive
    contradiction
  exact ite_eq_left zero

lemma original_inactive_enabled_domain (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (input numerator : Fin (2 ^ capacity)) (control work : Bool) (address : Address)
    (inactive : Control.digitEnabled capacity physical.stream physical.width physical.widthBound
      (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
        physical.inversionWithin input numerator (control, (false, work)), (address, 0)) = false) :
    Call.Sparse.Division.numericalDomain physical
      (Enable.step capacity physical.stream physical.width physical.widthBound
        (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
          physical.inversionWithin input numerator (control, (false, work)), (address, 0))) := by
  rw [actual_enable_inactive_fixed capacity physical.stream physical.width physical.widthBound
    _ inactive]
  apply Or.inr
  refine ⟨Inversion.Normal.Readout.seeded_work1_zero _ _ _ _ _ _,
    Inversion.Normal.Readout.seeded_arithmeticFlags _ _ _ _ _ _, ?_, inactive,
    Inversion.Normal.Readout.seeded_selectedCleanPool _ _ _ _ _ _,
    Inversion.Normal.Readout.seeded_internalControl _ _ _ _ _ _, ?_⟩
  · rw [← Call.Phase.Enable.window_flag capacity
      (Call.Phase.Enable.capacity_pos params physical.within)]
    exact Inversion.Normal.Readout.seeded_address_zero (Arithmetic.Sparse.modulus params)
      capacity physical.inversionWithin input numerator (control, (false, work)) ⟨1, by
        have positive := Call.Phase.Enable.capacity_pos params physical.within
        have sized := Nat.size_pos.mpr positive
        change 1 < capacity.size + 1
        omega⟩
  · exact congrArg (fun flags : Frame.Controls => flags.2.1)
      (Inversion.Normal.Readout.seeded_flags (Arithmetic.Sparse.modulus params) capacity
        physical.inversionWithin input numerator (control, (false, work)))

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
