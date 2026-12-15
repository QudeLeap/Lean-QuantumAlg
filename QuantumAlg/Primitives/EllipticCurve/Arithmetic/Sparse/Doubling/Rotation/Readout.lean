/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Rotation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Even.Readout
import all QuantumAlg.Util.Nat.FixedWidth.Rotation

/-! # Original low-bit and unsigned readout of the actual parameterized target rotation -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition

lemma rotation_target_value (params : Parameters) (state : Registers params) :
    (stepList (rotationGates params) state).1.2.val =
      Nat.FixedWidth.NearPower.rotatedWord (capacity params) state.1.2.val := by
  rw [rotationGates_step]
  exact Nat.FixedWidth.Rotation.rotateLeft_one_toNat (atLeastTwo params)
    (BitVec.ofFin (w := width params) state.1.2)

lemma rotation_target_control (params : Parameters) (state : Registers params) :
    (targetLow params).get (stepList (rotationGates params) state) =
      decide (capacity params ≤ 2 * state.1.2.val) := by
  rw [rotationGates_step]
  apply Bool.eq_iff_iff.mpr
  have actual := Bool.eq_iff_iff.mp
    (Nat.FixedWidth.Rotation.rotateLeft_one_low (atLeastTwo params)
      (BitVec.ofFin (w := width params) state.1.2))
  simp only [decide_eq_true_eq] at actual ⊢
  simpa only [targetLow, targetBit, MAU.Addition.TTK.ttkWithOverflowBit_get,
    MAU.Addition.TTK.ttkRightBit_get, capacity, BitVec.getLsbD, BitVec.val_toFin,
    BitVec.toNat_ofFin] using actual

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling
