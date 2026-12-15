module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Preparation.Tables
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Coordinates.Bases.Order
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Semantics

/-! # Original backend-neutral window rows mathematics

These are the same accepted mathematical declarations and computational values.
They preserve every original branch, index, scalar bound and signed row.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
noncomputable section
namespace Source

def signedRowPoint {width scalarWidth baseCount : Nat}
    (witness : Input.Witness width scalarWidth) (second : Bool) (index : Fin (baseCount + 1)) :
    ClassicalAlgorithms.EllipticCurve.Point witness.curve :=
  (2 ^ (16 * index.val)) •
    (if second then -witness.instanceData.targetPoint.toMathlib
      else witness.instanceData.basePoint.toMathlib)

lemma original_order_large {width scalarWidth : Nat}
    (witness : Input.Witness width scalarWidth)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth) :
    3 < witness.instanceData.subgroupOrder := by
  have lower := SuccessParameters.cutoff_lower scalarWidth
  change ¬ witness.instanceData.subgroupOrder ≤
    SuccessParameters.subgroupCutoff scalarWidth at large
  omega

lemma signedRowPoint_order {width scalarWidth baseCount : Nat}
    (witness : Input.Witness width scalarWidth) (second : Bool) (index : Fin (baseCount + 1))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth) :
    addOrderOf (signedRowPoint witness second index) = witness.instanceData.subgroupOrder := by
  apply WindowTables.pow_two_nsmul_addOrderOf _ _ _
    witness.instanceData.subgroupOrder_prime (original_order_large witness large)
  cases second with
  | false => exact OffsetPoint.Runtime.witness_base_order witness
  | true =>
      change addOrderOf (-witness.instanceData.targetPoint.toMathlib) = _
      rw [addOrderOf_neg]
      exact OffsetPoint.Runtime.Preparation.witness_target_order witness

lemma original_window_order_bound {width scalarWidth : Nat}
    (witness : Input.Witness width scalarWidth)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (window : Nat) (bounded : window ≤ 16) :
    2 ^ window < witness.instanceData.subgroupOrder := by
  have scan : SuccessParameters.smallScanBound scalarWidth <
      witness.instanceData.subgroupOrder :=
    lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.lt_of_not_ge large)
  have size := SuccessParameters.order_gt_65536_of_large scalarWidth
    witness.instanceData.subgroupOrder witness.order_le_capacity scan
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) bounded).trans_lt size

lemma original_selected_row_affine {width scalarWidth baseCount : Nat}
    (witness : Input.Witness width scalarWidth) (second : Bool) (index : Fin (baseCount + 1))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (window : Nat) (bounded : window ≤ 16) (digit : Fin (2 ^ window)) (active : 0 < digit.val) :
    ∃ selected : AffinePoint witness.curve.curve,
      selected.toMathlib = digit.val • signedRowPoint witness second index := by
  have nonzero : digit.val • signedRowPoint witness second index ≠ 0 :=
    nsmul_ne_zero_of_lt_addOrderOf (Nat.ne_of_gt active) (by
      rw [signedRowPoint_order witness second index large]
      exact digit.isLt.trans (original_window_order_bound witness large window bounded))
  cases actual : digit.val • signedRowPoint witness second index with
  | zero => exact False.elim (nonzero actual)
  | some x y nonsingular => exact ⟨⟨x, y, nonsingular⟩, rfl⟩

end Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
