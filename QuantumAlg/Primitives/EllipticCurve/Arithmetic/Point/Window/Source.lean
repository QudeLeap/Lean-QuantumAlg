module
import all QuantumAlg.Util.ExceptionalOffsetAveraging.Chronology
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Index
import all QuantumAlg.Util.Classical.EllipticCurve.Spec
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Preparation.Validity
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Core

/-! # The same complete branch, offset representative and admissibility source for both backends.

The full original representative proposition retains the complete pure blank tuple. No sparse
physical layout, program, Store, execution, numerical action or prepared-state premise is used.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
noncomputable section
namespace Source

def originalCompleteBranch (scalarWidth : Nat) :=
  Fin (2 ^ (scalarWidth + 4)) × Fin (2 ^ (scalarWidth + 4))

def originalWindowSelected (totalBits : Nat) (branch : Fin (2 ^ totalBits) × Fin (2 ^ totalBits))
    (step : Fin (Sampling.windowCount totalBits + Sampling.windowCount totalBits)) : Bool :=
  ExceptionalOffsetAveraging.Window.selected (2 ^ 16) (Sampling.windowCount totalBits)
    (branch.1.val, branch.2.val) (Sampling.chronologicalIndex totalBits step).row

def originalWindowAddend {width scalarWidth totalBits : Nat}
    (witness : Input.Witness width scalarWidth) (branch : Fin (2 ^ totalBits) × Fin (2 ^ totalBits))
    (step : Fin (Sampling.windowCount totalBits + Sampling.windowCount totalBits)) :
    witness.curve.curve.GroupPoint :=
  ExceptionalOffsetAveraging.Window.addend (2 ^ 16) (Sampling.windowCount totalBits)
    witness.instanceData.basePoint.toGroupPoint witness.instanceData.targetPoint.toGroupPoint⁻¹
    (branch.1.val, branch.2.val) (Sampling.chronologicalIndex totalBits step).row

def rawOffsetDomain {width scalarWidth : Nat} (witness : Input.Witness width scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape width)) : Prop :=
  ∃ scalar : Nat, 1 ≤ scalar ∧ scalar < witness.instanceData.subgroupOrder ∧
    scalar < 2 ^ scalarWidth ∧ value = OffsetPoint.Runtime.Preparation.rawOffset witness scalar

def originalOffsetBlank {width : Nat} (value : CShape.Value (PointEquality.RawPointShape width)) :
    Raw width :=
  (Inversion.Normal.Readout.blank width
    ⟨value.second.first.toNat, value.second.first.toNat_lt⟩
    ⟨value.second.second.toNat, value.second.second.toNat_lt⟩ (false, (false, false)), (0, 0))

lemma groupPoint_pow_toMathlib {width : Nat} (curve : CurveSpec width)
    (point : curve.curve.GroupPoint) (count : Nat) :
    (point ^ count).toMathlib = count • point.toMathlib := by
  have same := map_pow (groupPointEquiv curve.curve).mulEquiv point count
  change (point ^ count).toMathlib = count • point.toMathlib at same
  exact same

lemma groupPoint_affine_of_ne_one {width : Nat} (curve : CurveSpec width)
    (point : curve.curve.GroupPoint) (nonidentity : point ≠ 1) :
    ∃ first : AffinePoint curve.curve, first.toGroupPoint = point := by
  rcases point with ⟨point⟩
  cases point with
  | zero => exact False.elim (nonidentity rfl)
  | some x y nonsingular => exact ⟨⟨x, y, nonsingular⟩, rfl⟩

lemma original_offset_group_ne_one {width scalarWidth : Nat}
    (witness : Input.Witness width scalarWidth) (scalar : Nat)
    (lower : 1 ≤ scalar) (upper : scalar < witness.instanceData.subgroupOrder) :
    witness.instanceData.basePoint.toGroupPoint ^ scalar ≠ 1 := by
  intro zero
  have actual := congrArg GroupPoint.toMathlib zero
  rw [groupPoint_pow_toMathlib] at actual
  exact nsmul_ne_zero_of_lt_addOrderOf
    (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one lower))
    (upper.trans_eq (OffsetPoint.Runtime.witness_base_order witness).symm) actual

lemma original_raw_offset_affine {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth) (scalar : Nat)
    (lower : 1 ≤ scalar) (upper : scalar < witness.instanceData.subgroupOrder) :
    ∃ first : AffinePoint witness.curve.curve,
      first.toMathlib = scalar • witness.instanceData.basePoint.toMathlib ∧
      originalOffsetBlank (OffsetPoint.Runtime.Preparation.rawOffset witness scalar) =
        (Inversion.Normal.Readout.blank capacity (coordinateWord witness.curve first.x)
          (coordinateWord witness.curve first.y) (false, (false, false)), (0, 0)) := by
  obtain ⟨first, groupValue⟩ := groupPoint_affine_of_ne_one witness.curve _
    (original_offset_group_ne_one witness scalar lower upper)
  have represented := congrArg GroupPoint.toMathlib groupValue
  rw [groupPoint_pow_toMathlib] at represented
  have rawPoint : OffsetPoint.Runtime.Preparation.rawOffset witness scalar =
      .product (.bit false) (.product (.unsignedWord (coordinateWord witness.curve first.x))
        (.unsignedWord (coordinateWord witness.curve first.y))) :=
    congrArg (fun point => CShape.unpackEllipticCurvePoint capacity
      (encodePoint witness.curve point)) represented.symm
  refine ⟨first, represented, ?_⟩
  rw [rawPoint]
  rfl

lemma original_raw_offset_seed_blank {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (domain : rawOffsetDomain witness value) :
    ∃ scalar : Nat, ∃ first : AffinePoint witness.curve.curve,
      1 ≤ scalar ∧ scalar < witness.instanceData.subgroupOrder ∧
      first.toMathlib = scalar • witness.instanceData.basePoint.toMathlib ∧
      originalOffsetBlank value =
        (Inversion.Normal.Readout.blank capacity (coordinateWord witness.curve first.x)
          (coordinateWord witness.curve first.y) (false, (false, false)), (0, 0)) := by
  obtain ⟨scalar, lower, upper, _, raw⟩ := domain
  obtain ⟨first, represented, blank⟩ := original_raw_offset_affine witness scalar lower upper
  refine ⟨scalar, first, lower, upper, represented, ?_⟩
  rw [raw]
  exact blank

def rawOffsetAffineData {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity)) :
    Nat × AffinePoint witness.curve.curve := by
  classical
  exact if domain : rawOffsetDomain witness value then
    let supplied := original_raw_offset_seed_blank witness value domain
    (Classical.choose supplied, Classical.choose (Classical.choose_spec supplied))
  else (0, witness.instanceData.basePoint)

lemma rawOffsetAffineData_spec {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (domain : rawOffsetDomain witness value) :
    let actual := rawOffsetAffineData witness value
    1 ≤ actual.1 ∧ actual.1 < witness.instanceData.subgroupOrder ∧
      actual.2.toMathlib = actual.1 • witness.instanceData.basePoint.toMathlib ∧
      originalOffsetBlank value =
        (Inversion.Normal.Readout.blank capacity (coordinateWord witness.curve actual.2.x)
          (coordinateWord witness.curve actual.2.y) (false, (false, false)), (0, 0)) := by
  classical
  dsimp only [rawOffsetAffineData]
  rw [dite_eq_left domain]
  exact Classical.choose_spec (Classical.choose_spec
    (original_raw_offset_seed_blank witness value domain))

def originalFirstGoodEvent {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) : Bool := by
  classical
  exact decide (ExceptionalOffsetAveraging.Admissible
    (Sampling.windowCount (scalarWidth + 4) + Sampling.windowCount (scalarWidth + 4))
    (originalWindowSelected (scalarWidth + 4))
    (originalWindowAddend (totalBits := scalarWidth + 4) witness branch)
    (witness.instanceData.basePoint.toGroupPoint ^ (rawOffsetAffineData witness value).1) branch)

lemma originalFirstGoodEvent_iff {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (value : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) :
    originalFirstGoodEvent witness value branch = true ↔
      ExceptionalOffsetAveraging.Admissible
        (Sampling.windowCount (scalarWidth + 4) + Sampling.windowCount (scalarWidth + 4))
        (originalWindowSelected (scalarWidth + 4))
        (originalWindowAddend (totalBits := scalarWidth + 4) witness branch)
        (witness.instanceData.basePoint.toGroupPoint ^ (rawOffsetAffineData witness value).1)
        branch := by
  classical
  exact decide_eq_true_iff

end Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
