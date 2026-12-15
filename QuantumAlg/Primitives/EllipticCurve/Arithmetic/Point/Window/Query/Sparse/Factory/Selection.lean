module
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source.Index
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source.Chronology

/-! # Pure first-window input facts for the unchanged current nominal domain -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
noncomputable section

namespace Query.Sparse.Source

lemma original_active_window_mathlib_affine {width scalarWidth totalBits : Nat}
    (witness : Input.Witness width scalarWidth)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (branch : Fin (2 ^ totalBits) × Fin (2 ^ totalBits)) (index : Sampling.WindowIndex totalBits)
    (active : ExceptionalOffsetAveraging.Window.selected (2 ^ 16) (Sampling.windowCount totalBits)
      (branch.1.val, branch.2.val) index.row = true) :
    ∃ selected : AffinePoint witness.curve.curve,
      selected.toMathlib =
        ExceptionalOffsetAveraging.Window.address (2 ^ 16) (Sampling.windowCount totalBits)
          (branch.1.val, branch.2.val) index.row •
            Window.Source.originalWindowPoint witness index := by
  let signedIndex : Fin (Sampling.windowCount totalBits + 1) :=
    ⟨index.logical.val, Nat.lt_succ_of_lt index.logical.isLt⟩
  let second := index.stream.val != 0
  let digit : Fin (2 ^ index.activeWidth) :=
    ⟨ExceptionalOffsetAveraging.Window.address (2 ^ 16) (Sampling.windowCount totalBits)
      (branch.1.val, branch.2.val) index.row,
      Window.Source.original_window_address_bound branch index⟩
  have positive : 0 < digit.val := Nat.pos_of_ne_zero (of_decide_eq_true active)
  obtain ⟨selected, represented⟩ := Window.Source.original_selected_row_affine
    (baseCount := Sampling.windowCount totalBits) witness second signedIndex large
    index.activeWidth index.activeWidth_bound digit positive
  refine ⟨selected, ?_⟩
  by_cases first : index.stream.val = 0
  all_goals simpa [Window.Source.signedRowPoint, Window.Source.originalWindowPoint,
    digit, second, signedIndex, first] using represented

lemma original_active_window_affine {width scalarWidth totalBits : Nat}
    (witness : Input.Witness width scalarWidth)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (branch : Fin (2 ^ totalBits) × Fin (2 ^ totalBits)) (index : Sampling.WindowIndex totalBits)
    (active : ExceptionalOffsetAveraging.Window.selected (2 ^ 16) (Sampling.windowCount totalBits)
      (branch.1.val, branch.2.val) index.row = true) :
    ∃ selected : AffinePoint witness.curve.curve,
      selected.toGroupPoint = ExceptionalOffsetAveraging.Window.addend (2 ^ 16)
        (Sampling.windowCount totalBits) witness.instanceData.basePoint.toGroupPoint
        witness.instanceData.targetPoint.toGroupPoint⁻¹ (branch.1.val, branch.2.val) index.row := by
  obtain ⟨selected, represented⟩ :=
    original_active_window_mathlib_affine witness large branch index active
  refine ⟨selected, ?_⟩
  apply (groupPointEquiv witness.curve.curve).injective
  change selected.toMathlib =
    (ExceptionalOffsetAveraging.Window.addend (2 ^ 16) (Sampling.windowCount totalBits)
      witness.instanceData.basePoint.toGroupPoint witness.instanceData.targetPoint.toGroupPoint⁻¹
      (branch.1.val, branch.2.val) index.row).toMathlib
  rw [Window.Source.original_window_addend_toMathlib]
  exact represented



end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window


namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.EllipticCurve
noncomputable section
namespace Query.Sparse.Source

lemma original_window_selected_toMathlib {width scalarWidth totalBits : Nat}
    (witness : Input.Witness width scalarWidth)
    (branch : Fin (2 ^ totalBits) × Fin (2 ^ totalBits)) (index : Sampling.WindowIndex totalBits)
    (selected : AffinePoint witness.curve.curve)
    (represented : selected.toGroupPoint = ExceptionalOffsetAveraging.Window.addend (2 ^ 16)
      (Sampling.windowCount totalBits) witness.instanceData.basePoint.toGroupPoint
      witness.instanceData.targetPoint.toGroupPoint⁻¹ (branch.1.val, branch.2.val) index.row) :
    selected.toMathlib = (originalWindowQueryDigit branch index width).val •
      originalWindowPoint witness index := by
  have actual := congrArg GroupPoint.toMathlib represented
  rw [original_window_addend_toMathlib] at actual
  exact actual

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window


namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
noncomputable section
namespace Query.Sparse.Source

def originalWindowSelectedData {capacity scalarWidth totalBits : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (branch : Fin (2 ^ totalBits) × Fin (2 ^ totalBits)) (index : Sampling.WindowIndex totalBits) :
    AffinePoint witness.curve.curve := by
  classical
  exact if large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth then
    if active : ExceptionalOffsetAveraging.Window.selected (2 ^ 16) (Sampling.windowCount totalBits)
        (branch.1.val, branch.2.val) index.row = true then
      Classical.choose (original_active_window_affine witness large branch index active)
    else witness.instanceData.basePoint
  else witness.instanceData.basePoint

lemma originalWindowSelectedData_group {capacity scalarWidth totalBits : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (branch : Fin (2 ^ totalBits) × Fin (2 ^ totalBits)) (index : Sampling.WindowIndex totalBits)
    (active : ExceptionalOffsetAveraging.Window.selected (2 ^ 16) (Sampling.windowCount totalBits)
      (branch.1.val, branch.2.val) index.row = true) :
    (originalWindowSelectedData witness branch index).toGroupPoint =
      ExceptionalOffsetAveraging.Window.addend (2 ^ 16) (Sampling.windowCount totalBits)
        witness.instanceData.basePoint.toGroupPoint witness.instanceData.targetPoint.toGroupPoint⁻¹
        (branch.1.val, branch.2.val) index.row := by
  classical
  dsimp only [originalWindowSelectedData]
  rw [dite_eq_left large, dite_eq_left active]
  exact Classical.choose_spec (original_active_window_affine witness large branch index active)

lemma originalWindowSelectedData_toMathlib {capacity scalarWidth totalBits : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (branch : Fin (2 ^ totalBits) × Fin (2 ^ totalBits)) (index : Sampling.WindowIndex totalBits)
    (active : ExceptionalOffsetAveraging.Window.selected (2 ^ 16) (Sampling.windowCount totalBits)
      (branch.1.val, branch.2.val) index.row = true) :
    (originalWindowSelectedData witness branch index).toMathlib =
      (originalWindowQueryDigit branch index capacity).val • originalWindowPoint witness index :=
  original_window_selected_toMathlib witness branch index _
    (originalWindowSelectedData_group witness large branch index active)

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
