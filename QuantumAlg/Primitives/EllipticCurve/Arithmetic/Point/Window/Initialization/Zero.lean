/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization.Blank
import all QuantumAlg.Components.Encoded.Circuit.Placement
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Seed

/-!
# Complete affine loading from the literal zero bank

The original blank with zero controls and suffix is exactly the physical
zero basis label. The affine native word sends it to the same complete
blank containing both full coordinates. All padding and work positions are
included in this equality; no choice of a preimage supplies the input label.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Initialization

noncomputable section

open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned

/-- The original complete blank with zero controls, address and selector deficit. -/
def zeroRaw (capacity : Nat) : Raw capacity :=
  (Inversion.Normal.Readout.blank capacity 0 0 (false, (false, false)), (0, 0))

private lemma zero_reverse (width : Nat) : (0#width).reverse = 0#width := by
  apply BitVec.eq_of_getMsbD_eq
  intro index _
  simp only [BitVec.getMsbD_reverse, BitVec.getLsbD_zero, BitVec.getMsbD_zero]

private lemma product_zero {Left Right : Type}
    (left : BinaryLabelEncoding Left) (right : BinaryLabelEncoding Right)
    (x : Left) (y : Right) (first : (left.encode x).val = 0)
    (second : (right.encode y).val = 0) :
    ((BinaryLabelEncoding.prod left right).encode (x, y)).val = 0 := by
  rw [BinaryLabelEncoding.prod_encode, UnitaryCircuit.prodEquiv_value, first, second]
  simp only [Nat.mul_zero, Nat.add_zero]

private lemma register_zero (capacity : Nat) :
    ((SharedEEA.encoding capacity).encode (ResidentSeed.blank capacity 0)).val = 0 := by
  change ((tupleEncoding capacity).encode
    ((0, 0), (((0, 0), (0, 0)), (((false, false), (false, false)), false)))).val = 0
  repeat' apply product_zero
  all_goals exact BitVec.toNat_zero

private lemma point_zero (capacity : Nat) :
    ((Frame.encoding capacity).encode
      (Inversion.Normal.Readout.blank capacity 0 0 (false, (false, false)))).val = 0 := by
  have shape : Inversion.Normal.Readout.blank capacity 0 0 (false, (false, false)) =
      (((ResidentSeed.blank capacity 0, (0, (0, false))), 0),
        (false, (false, false))) := by
    unfold Inversion.Normal.Readout.blank
    change ControlledResidentSeed.blank capacity ((0#capacity).setWidth (capacity + 3))
      (0, (0, false)) (false, (false, false)) 0 = _
    rw [BitVec.setWidth_zero]
    simp only [ControlledResidentSeed.blank, ControlledResidentFrame.reassemble,
      OutputOrientation.grouping, Equiv.coe_fn_symm_mk, ResidentSeed.blank, zero_reverse]
    rfl
  rw [shape]
  apply product_zero
  · apply product_zero
    · apply product_zero
      · exact register_zero capacity
      · apply product_zero
        · exact BitVec.toNat_zero
        · exact product_zero _ _ _ _ BitVec.toNat_zero rfl
    · rfl
  · exact product_zero _ _ _ _ rfl (product_zero _ _ _ _ rfl rfl)

lemma zeroRaw_encode (capacity : Nat) : (encoding capacity).encode (zeroRaw capacity) = 0 := by
  apply Fin.ext
  exact product_zero _ _ _ _ (point_zero capacity) (product_zero _ _ _ _ rfl rfl)

lemma zeroRaw_basis_at (capacity : Nat)
    (physical : QubitLayout (encoding capacity).width) :
    physical.basisEquiv.symm
      ((encoding capacity).encode (zeroRaw capacity)) = fun _ => 0 := by
  funext index
  change (BinaryBasis.bigEndianEquiv (encoding capacity).width).symm
    ((encoding capacity).encode (zeroRaw capacity)) index = 0
  rw [zeroRaw_encode, BinaryBasis.bigEndianEquiv_symm_value]
  change finTwoEquiv.symm ((0 : Nat).testBit index.rev.val) = 0
  rw [Nat.zero_testBit]
  rfl

lemma zeroRaw_basis (capacity : Nat) :
    (QubitLayout.canonical (encoding capacity).width).basisEquiv.symm
      ((encoding capacity).encode (zeroRaw capacity)) = fun _ => 0 :=
  zeroRaw_basis_at capacity (QubitLayout.canonical _)

lemma step_zeroRaw {capacity : Nat} (x y : Fin (2 ^ capacity)) :
    step x y (zeroRaw capacity) =
      (Inversion.Normal.Readout.blank capacity x y (false, (false, false)), (0, 0)) :=
  step_blank x y (false, (false, false)) (0, 0)

/-- The actual native word sends physical zero to the complete loaded blank. -/
lemma program_zero {capacity : Nat} (x y : Fin (2 ^ capacity))
    (environment : OracleModel.empty.Interpretation) :
    (program x y).applyNormalized environment (NormalizedVector.ket (fun _ => 0)) =
      NormalizedVector.ket
        ((QubitLayout.canonical (encoding capacity).width).basisEquiv.symm
          ((encoding capacity).encode
            (Inversion.Normal.Readout.blank capacity x y (false, (false, false)), (0, 0)))) := by
  have actual := (program_realizes x y environment).apply_encoded_ket (zeroRaw capacity)
  rw [zeroRaw_basis, step_zeroRaw] at actual
  exact actual

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Initialization
