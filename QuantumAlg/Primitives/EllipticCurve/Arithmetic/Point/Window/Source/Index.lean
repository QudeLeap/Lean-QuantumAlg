module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source.Digit
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source.Rows

/-! # Original backend-neutral window index mathematics

These are the same accepted mathematical declarations and computational values.
They preserve every original branch, index, scalar bound and signed row.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
open ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Source

def originalWindowPoint {width scalarWidth totalBits : Nat}
    (witness : Input.Witness width scalarWidth) (index : Sampling.WindowIndex totalBits) :
    ClassicalAlgorithms.EllipticCurve.Point witness.curve :=
  (2 ^ (16 * index.logical.val)) •
    (if index.stream.val = 0 then witness.instanceData.basePoint.toMathlib
      else -witness.instanceData.targetPoint.toMathlib)

def signedRowIndex {baseCount : Nat} (second : Bool) (index : Fin (baseCount + 1)) :
    Fin (2 * (baseCount + 1)) :=
  if second then secondBaseRows index else firstBaseRows index

lemma original_window_factory_count (scalarWidth : Nat) :
    Sampling.windowCount (scalarWidth + 4) =
      SmallOrder.Preparation.windowBaseCount scalarWidth + 1 := by
  unfold Sampling.windowCount Nat.FixedWidth.Window.Chronology.windowCount
    SmallOrder.Preparation.windowBaseCount
  split_ifs <;> omega

def originalWindowTableIndex {scalarWidth : Nat}
    (index : Sampling.WindowIndex (scalarWidth + 4)) :
    Fin (SmallOrder.Preparation.windowBaseCount scalarWidth + 1) :=
  ⟨index.logical.val, by
    rw [← original_window_factory_count]
    exact index.logical.isLt⟩

def originalWindowTableRow {scalarWidth : Nat}
    (index : Sampling.WindowIndex (scalarWidth + 4)) :
    Fin (2 * (SmallOrder.Preparation.windowBaseCount scalarWidth + 1)) :=
  signedRowIndex (index.stream.val != 0) (originalWindowTableIndex index)

lemma original_window_factory_point {width scalarWidth : Nat}
    (witness : Input.Witness width scalarWidth)
    (index : Sampling.WindowIndex (scalarWidth + 4)) :
    signedRowPoint witness (index.stream.val != 0) (originalWindowTableIndex index) =
      originalWindowPoint witness index := by
  by_cases first : index.stream.val = 0
  all_goals simp [signedRowPoint, originalWindowPoint, originalWindowTableIndex, first]

def originalFirstStep (scalarWidth : Nat) :
    Fin (Sampling.windowCount (scalarWidth + 4) + Sampling.windowCount (scalarWidth + 4)) :=
  ⟨0, by
    have count := original_window_factory_count scalarWidth
    omega⟩

def originalFirstIndex (scalarWidth : Nat) : Sampling.WindowIndex (scalarWidth + 4) :=
  Sampling.chronologicalIndex (scalarWidth + 4) (originalFirstStep scalarWidth)

end Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
