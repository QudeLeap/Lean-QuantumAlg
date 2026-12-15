module
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Math
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Column.Widths
import all
  QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Address.Zero

/-! # Pure first-window input facts for the unchanged current nominal domain -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open EncodedBit EncodedBit.WindowLookup
noncomputable section

lemma runtime_index_zero_iff {width : Nat} (top : Bool) (address : Fin (2 ^ width)) :
    (RuntimeTable.index top address).val = 0 ↔ top = false ∧ address.val = 0 := by
  cases top <;> simp [RuntimeTable.index]

lemma original_active_runtime_index_positive (capacity : Nat) (stream : Fin 2) (width : Nat)
    (bounded : width ≤ 15) (state : Raw capacity)
    (active : Control.digitEnabled capacity stream width bounded state = true) :
    0 < (RuntimeTable.index
      (((selector capacity stream width bounded).stack ⟨0, by omega⟩).get state)
      ((selector capacity stream width bounded).addressLabelAt width 0 (by omega) 0
        (by omega) state)).val := by
  by_contra notPositive
  have zero := Nat.eq_zero_of_not_pos notPositive
  obtain ⟨top, address⟩ := (runtime_index_zero_iff _ _).mp zero
  have allAddress := ((selector capacity stream width bounded).addressLabelAt_zero_iff state).mp
    address
  have allBits : ∀ index, (digitBit capacity stream width bounded index).get state = false := by
    intro index
    refine Fin.cases ?_ (fun address => ?_) index
    · exact top
    · exact allAddress address
  have inactive : Control.digitEnabled capacity stream width bounded state = false := by
    simp [Control.digitEnabled, allBits]
  rw [active] at inactive
  contradiction

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window


namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open EncodedBit EncodedBit.WindowLookup
noncomputable section

lemma original_positive_runtime_index_active (capacity : Nat) (stream : Fin 2) (width : Nat)
    (bounded : width ≤ 15) (state : Raw capacity)
    (positive : 0 < (RuntimeTable.index
      (((selector capacity stream width bounded).stack ⟨0, by omega⟩).get state)
      ((selector capacity stream width bounded).addressLabelAt width 0 (by omega) 0
        (by omega) state)).val) :
    Control.digitEnabled capacity stream width bounded state = true := by
  by_contra inactive
  have zero : ∀ index, (digitBit capacity stream width bounded index).get state = false := by
    simpa [Control.digitEnabled] using inactive
  have address := (selector capacity stream width bounded).addressLabelAt_zero_iff state
  have lowZero : ((selector capacity stream width bounded).addressLabelAt width 0 (by omega) 0
      (by omega) state).val = 0 := address.mpr (fun index => zero index.succ)
  have topZero := zero (0 : Fin (width + 1))
  have fullZero : (RuntimeTable.index
      (((selector capacity stream width bounded).stack ⟨0, by omega⟩).get state)
      ((selector capacity stream width bounded).addressLabelAt width 0 (by omega) 0
        (by omega) state)).val = 0 :=
    (runtime_index_zero_iff _ _).mpr ⟨topZero, lowZero⟩
  omega

namespace Query.Sparse.Source
end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window


namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open EncodedBit EncodedBit.WindowLookup
noncomputable section

lemma runtime_digit_enabled_eq_index (capacity : Nat) (stream : Fin 2) (width : Nat)
    (bounded : width ≤ 15) (state : Raw capacity) :
    Control.digitEnabled capacity stream width bounded state =
      decide ((RuntimeTable.index
        (((selector capacity stream width bounded).stack ⟨0, by omega⟩).get state)
        ((selector capacity stream width bounded).addressLabelAt width 0 (by omega) 0
          (by omega) state)).val ≠ 0) := by
  cases enabled : Control.digitEnabled capacity stream width bounded state
  · apply Eq.symm
    apply decide_eq_false
    intro nonzero
    have positive := original_positive_runtime_index_active capacity stream width bounded state
      (Nat.pos_of_ne_zero nonzero)
    rw [enabled] at positive
    contradiction
  · apply Eq.symm
    apply decide_eq_true
    exact Nat.ne_of_gt
      (original_active_runtime_index_positive capacity stream width bounded state enabled)

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window


namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.EllipticCurve
noncomputable section
namespace Query.Sparse.Source

lemma original_window_branch_represented_of_digit {capacity scalarWidth totalBits : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (branch : Fin (2 ^ totalBits) × Fin (2 ^ totalBits)) (index : Sampling.WindowIndex totalBits)
    (digit : Fin (2 ^ (index.queryHighRemaining capacity + index.queryLowWidth capacity + 1)))
    (matched : digit = originalWindowQueryDigit branch index capacity) :
    ExceptionalOffsetAveraging.Window.selected (2 ^ 16) (Sampling.windowCount totalBits)
      (branch.1.val, branch.2.val) index.row = true →
      (originalWindowSelectedData witness branch index).toMathlib =
        digit.val • originalWindowPoint witness index := by
  intro active
  rw [matched]
  exact originalWindowSelectedData_toMathlib witness large branch index active

lemma original_window_branch_represented {capacity scalarWidth totalBits : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (branch : Fin (2 ^ totalBits) × Fin (2 ^ totalBits))
    (index : Sampling.WindowIndex totalBits) (state : Raw capacity)
    (matched :
      let width := index.queryHighRemaining capacity + index.queryLowWidth capacity
      let bounded := index.queryAddressBound capacity
      RuntimeTable.index ((streamBit capacity index.stream).get state)
        ((selector capacity index.stream width bounded).addressLabelAt width 0 (by omega) 0
          (by omega) state) = originalWindowQueryDigit branch index capacity) :
    let width := index.queryHighRemaining capacity + index.queryLowWidth capacity
    let bounded := index.queryAddressBound capacity
    (ExceptionalOffsetAveraging.Window.selected (2 ^ 16) (Sampling.windowCount totalBits)
        (branch.1.val, branch.2.val) index.row =
      true →
      (originalWindowSelectedData witness branch index).toMathlib =
        (RuntimeTable.index ((streamBit capacity index.stream).get state)
          ((selector capacity index.stream width bounded).addressLabelAt width 0 (by omega) 0
            (by omega) state)).val • originalWindowPoint witness index) := by
  exact original_window_branch_represented_of_digit
    witness large branch index _ matched

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window


namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.EllipticCurve
noncomputable section
namespace Query.Sparse.Source

lemma original_window_branch_enabled_of_digit {capacity totalBits : Nat}
    (branch : Fin (2 ^ totalBits) × Fin (2 ^ totalBits)) (index : Sampling.WindowIndex totalBits)
    (digit : Fin (2 ^ (index.queryHighRemaining capacity + index.queryLowWidth capacity + 1)))
    (matched : digit = originalWindowQueryDigit branch index capacity) :
    decide (digit.val ≠ 0) =
      ExceptionalOffsetAveraging.Window.selected (2 ^ 16) (Sampling.windowCount totalBits)
        (branch.1.val, branch.2.val) index.row := by
  rw [matched]
  rfl

lemma original_window_branch_enabled {capacity totalBits : Nat}
    (branch : Fin (2 ^ totalBits) × Fin (2 ^ totalBits))
    (index : Sampling.WindowIndex totalBits) (state : Raw capacity)
    (matched :
      let width := index.queryHighRemaining capacity + index.queryLowWidth capacity
      let bounded := index.queryAddressBound capacity
      RuntimeTable.index ((streamBit capacity index.stream).get state)
        ((selector capacity index.stream width bounded).addressLabelAt width 0 (by omega) 0
          (by omega) state) = originalWindowQueryDigit branch index capacity) :
    let width := index.queryHighRemaining capacity + index.queryLowWidth capacity
    let bounded := index.queryAddressBound capacity
    Control.digitEnabled capacity index.stream width bounded state =
      ExceptionalOffsetAveraging.Window.selected (2 ^ 16) (Sampling.windowCount totalBits)
        (branch.1.val, branch.2.val) index.row := by
  exact (runtime_digit_enabled_eq_index capacity index.stream
    (index.queryHighRemaining capacity + index.queryLowWidth capacity)
    (index.queryAddressBound capacity) state).trans
      (original_window_branch_enabled_of_digit branch index _ matched)

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
