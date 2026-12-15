/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Frame

/-!
# Original capacity-parametric point word and borrowed-flag ports

Every word has its complete physical capacity. The finite choice of a word
port changes only the selected actual lens; it never changes the ambient
register shape. All three payloads and the three scan-pool borrow positions
are physically distinct without assumptions on quantum values.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

noncomputable section

open MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned

/-- The three complete original physical payloads. -/
inductive WordPort where
  /-- The first full-capacity shared work payload. -/
  | work1
  /-- The second full-capacity shared work payload. -/
  | work2
  /-- The full-capacity independent numerator payload. -/
  | numerator
deriving DecidableEq

namespace WordPort

/-- Select the actual physical numerical bit at the chosen full-capacity payload port. -/
def bit (capacity : Nat) : WordPort → Fin capacity → EncodedBit (Frame.encoding capacity)
  | .work1 => Frame.work1Bit capacity
  | .work2 => Frame.work2Bit capacity
  | .numerator => Frame.numeratorBit capacity

/-- Read the entire capacity-wide numerical payload at the chosen actual port. -/
def value {capacity : Nat} : WordPort → Frame.Raw capacity → Fin (2 ^ capacity)
  | .work1 => Frame.work1
  | .work2 => Frame.work2
  | .numerator => Frame.numerator

/-- These are the actual original physical positions, including numerator endianness. -/
def physicalIndex (capacity : Nat) : WordPort → Fin capacity → Nat
  | .work1, index => index.val
  | .work2, index => capacity + 3 + index.val
  | .numerator, index => (Scanned.encoding capacity).width + (capacity - 1 - index.val)

lemma bit_wire (capacity : Nat) (port : WordPort) (index : Fin capacity) :
    (port.bit capacity index).wire.val = port.physicalIndex capacity index := by
  cases port with
  | work1 => exact Frame.work1Bit_wire capacity index
  | work2 => exact Frame.work2Bit_wire capacity index
  | numerator => exact Frame.numeratorBit_wire capacity index

lemma bit_get (capacity : Nat) (port : WordPort) (index : Fin capacity)
    (state : Frame.Raw capacity) :
    (port.bit capacity index).get state = (port.value state).val.testBit index.val := by
  cases port with
  | work1 => exact Frame.work1Bit_get capacity index state
  | work2 => exact Frame.work2Bit_get capacity index state
  | numerator => exact Frame.numeratorBit_get capacity index state

lemma bit_index_injective (capacity : Nat) (port : WordPort) :
    Function.Injective (fun index : Fin capacity => (port.bit capacity index).wire) := by
  intro left right same
  apply Fin.ext
  have positions := congrArg Fin.val same
  rw [bit_wire, bit_wire] at positions
  have leftBound := left.isLt
  have rightBound := right.isLt
  cases port <;> simp only [physicalIndex] at positions <;> omega

lemma bit_ports_disjoint (capacity : Nat) (left right : WordPort) (different : left ≠ right)
    (first second : Fin capacity) :
    (left.bit capacity first).wire ≠ (right.bit capacity second).wire := by
  intro same
  have positions := congrArg Fin.val same
  rw [bit_wire, bit_wire] at positions
  have firstBound := first.isLt
  have secondBound := second.isLt
  have scanWidth := Scanned.encoding_width capacity
  cases left <;> cases right <;> simp only [physicalIndex] at positions <;>
    first | exact different rfl | omega

/-- Distinct word/bit pairs name genuinely distinct original physical systems. -/
lemma bit_port_injective (capacity : Nat) :
    Function.Injective
      (fun port : WordPort × Fin capacity => (port.1.bit capacity port.2).wire) := by
  rintro ⟨left, first⟩ ⟨right, second⟩ same
  have samePort : left = right := by
    by_contra different
    exact bit_ports_disjoint capacity left right different first second same
  cases samePort
  exact congrArg (fun index => (left, index)) (bit_index_injective capacity left same)

end WordPort

/-- Reduction, latch and lowering retain their original three pool positions. -/
def arithmeticFlag (capacity : Nat) (index : Fin 3) : EncodedBit (Frame.encoding capacity) :=
  if index.val = 0 then Frame.reductionBit capacity
  else if index.val = 1 then Frame.latchBit capacity else Frame.loweringBit capacity

/-- Actual addresses of the original reduction, latch and lowering pool systems. -/
def arithmeticFlagIndex (capacity : Nat) (index : Fin 3) : Nat :=
  (MAU.Inversion.SharedEEA.encoding capacity).width +
    if index.val = 0 then 0
    else if index.val = 1 then NumberTheory.SharedEEA.ScanMetadata.addressWidth capacity
    else 2 * NumberTheory.SharedEEA.ScanMetadata.addressWidth capacity

lemma arithmeticFlag_wire (capacity : Nat) (index : Fin 3) :
    (arithmeticFlag capacity index).wire.val = arithmeticFlagIndex capacity index := by
  unfold arithmeticFlag arithmeticFlagIndex
  split_ifs
  · exact Frame.reductionBit_wire capacity
  · exact Frame.latchBit_wire capacity
  · exact Frame.loweringBit_wire capacity

lemma arithmeticFlag_injective (capacity : Nat) :
    Function.Injective (fun index : Fin 3 => (arithmeticFlag capacity index).wire) := by
  intro left right same
  apply Fin.ext
  have positions := congrArg Fin.val same
  rw [arithmeticFlag_wire, arithmeticFlag_wire] at positions
  have leftBound := left.isLt
  have rightBound := right.isLt
  have addressPositive : 0 < NumberTheory.SharedEEA.ScanMetadata.addressWidth capacity := by
    unfold NumberTheory.SharedEEA.ScanMetadata.addressWidth
    omega
  unfold arithmeticFlagIndex at positions
  split_ifs at positions <;> omega

lemma word_flag_disjoint (capacity : Nat) (port : WordPort) (index : Fin capacity)
    (flag : Fin 3) : (port.bit capacity index).wire ≠ (arithmeticFlag capacity flag).wire := by
  intro same
  have positions := congrArg Fin.val same
  rw [WordPort.bit_wire, arithmeticFlag_wire] at positions
  have indexBound := index.isLt
  have originalWidth := MAU.Inversion.SharedEEA.encoding_width capacity
  have scanWidth := Scanned.encoding_width capacity
  unfold NumberTheory.SharedEEA.ScanMetadata.poolWidth at scanWidth
  unfold arithmeticFlagIndex at positions
  split_ifs at positions <;> cases port <;>
    simp only [WordPort.physicalIndex] at positions <;> omega

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
