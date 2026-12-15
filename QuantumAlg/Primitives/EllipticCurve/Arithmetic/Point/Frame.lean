/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.WidthPlacement
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Registers.Coordinates
import all QuantumAlg.Components.Encoded.BitGates.WirePlacement

/-!
# The complete capacity-parametric three-word point frame

Both shared words retain their full payload capacity and three physical tail
positions. The independent numerator has that same real payload capacity.
All four finite lengths, five internal flags, the complete address/prefix/pool
and C/N/W remain resident. Field readouts can subsequently select fewer bits;
no high physical payload bit is removed by a numerical range promise.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Frame

noncomputable section

open BinaryLabelEncoding
open MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned

/-- The original external point control C, normal selector N and arithmetic work W. -/
abbrev Controls := ControlledResidentFrame.Flags

/-- The unchanged ordered binary encoding of C, N and W. -/
def controlsEncoding : BinaryLabelEncoding Controls := ControlledResidentFrame.flagsEncoding

/-- The exact original output-copy frame and all three independent C/N/W wires. -/
abbrev Raw (capacity : Nat) := ControlledResidentFrame.Data capacity

/-- Encoding reuses every original shared-EEA coordinate without a basis change. -/
def encoding (capacity : Nat) : BinaryLabelEncoding (Raw capacity) :=
  ControlledResidentFrame.encoding capacity

lemma encoding_width (capacity : Nat) :
    (encoding capacity).width = 3 * capacity + 6 * capacity.size + 17 := by
  change (Scanned.encoding capacity).width + capacity + (1 + (1 + 1)) = _
  rw [Scanned.encoding_width]
  unfold NumberTheory.SharedEEA.ScanMetadata.poolWidth
    NumberTheory.SharedEEA.ScanMetadata.addressWidth
  omega

lemma encoding_surjective (capacity : Nat) :
    Function.Surjective (encoding capacity).encode :=
  ControlledResidentWidthPlacement.encoding_total capacity

/-- Every complete original scan bit keeps its real physical position. -/
def scanBit (capacity : Nat) (bit : EncodedBit (Scanned.encoding capacity)) :
    EncodedBit (encoding capacity) :=
  prodLeftBit (Scanned.OutputCopy.encoding capacity) controlsEncoding
    (prodLeftBit (Scanned.encoding capacity) (finIdentity capacity) bit)

lemma scanBit_wire (capacity : Nat) (bit : EncodedBit (Scanned.encoding capacity)) :
    (scanBit capacity bit).wire.val = bit.wire.val := rfl

lemma scanBit_get (capacity : Nat) (bit : EncodedBit (Scanned.encoding capacity))
    (state : Raw capacity) : (scanBit capacity bit).get state = bit.get state.1.1 := rfl

/-- Read either entire shared word, including all three original tail positions. -/
def work1ExtendedBit (capacity : Nat) (index : Fin (capacity + 3)) :
    EncodedBit (encoding capacity) :=
  scanBit capacity (Scanned.sourceBit capacity
    (MAU.Inversion.SharedEEA.firstWordBit capacity index))

/-- Read the complete second shared word, including all three original tail positions. -/
def work2ExtendedBit (capacity : Nat) (index : Fin (capacity + 3)) :
    EncodedBit (encoding capacity) :=
  scanBit capacity (Scanned.sourceBit capacity
    (MAU.Inversion.SharedEEA.secondWordBit capacity index))

/-- Arithmetic payload bit i retains the original physical little-endian coordinate i. -/
def work1Bit (capacity : Nat) (index : Fin capacity) : EncodedBit (encoding capacity) :=
  work1ExtendedBit capacity ⟨index.val, by omega⟩

/-- Arithmetic payload bit i of the full-capacity second physical shared word. -/
def work2Bit (capacity : Nat) (index : Fin capacity) : EncodedBit (encoding capacity) :=
  work2ExtendedBit capacity ⟨index.val, by omega⟩

/-- The complete separate numerator has capacity bits in its original numerical order. -/
def numeratorBit (capacity : Nat) (index : Fin capacity) : EncodedBit (encoding capacity) :=
  prodLeftBit (Scanned.OutputCopy.encoding capacity) controlsEncoding
    (prodRightBit (Scanned.encoding capacity) (finIdentity capacity)
      (finIdentityBit capacity (WireAddress.littleEndianWire index)))

lemma work1Bit_wire (capacity : Nat) (index : Fin capacity) :
    (work1Bit capacity index).wire.val = index.val := rfl

lemma work2Bit_wire (capacity : Nat) (index : Fin capacity) :
    (work2Bit capacity index).wire.val = capacity + 3 + index.val := rfl

lemma numeratorBit_wire (capacity : Nat) (index : Fin capacity) :
    (numeratorBit capacity index).wire.val =
      (Scanned.encoding capacity).width + (capacity - 1 - index.val) := rfl

/-- All payload values are full-capacity words; the tail systems remain separate physical bits. -/
def work1 {capacity : Nat} (state : Raw capacity) : Fin (2 ^ capacity) :=
  BitVec.equivFin (state.1.1.1.firstWord.reverse.setWidth capacity)

/-- The complete-capacity second payload in its original numerical little-endian orientation. -/
def work2 {capacity : Nat} (state : Raw capacity) : Fin (2 ^ capacity) :=
  MAU.Inversion.SharedEEA.OutputCopy.value state.1.1.1

/-- The whole separate capacity-word numerator, including any high physical payload bits. -/
def numerator {capacity : Nat} (state : Raw capacity) : Fin (2 ^ capacity) := state.1.2

lemma work1Bit_get (capacity : Nat) (index : Fin capacity) (state : Raw capacity) :
    (work1Bit capacity index).get state = (work1 state).val.testBit index.val := by
  change (MAU.Inversion.SharedEEA.firstWordBit capacity ⟨index.val, by omega⟩).get
      state.1.1.1 = (state.1.1.1.firstWord.reverse.setWidth capacity).getLsbD index.val
  rw [MAU.Inversion.SharedEEA.firstWordBit_get,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_reverse]
  simp only [index.isLt, decide_true, Bool.true_and]

lemma work2Bit_get (capacity : Nat) (index : Fin capacity) (state : Raw capacity) :
    (work2Bit capacity index).get state = (work2 state).val.testBit index.val := by
  change (MAU.Inversion.SharedEEA.secondWordBit capacity ⟨index.val, by omega⟩).get
      state.1.1.1 = (state.1.1.1.secondWord.reverse.setWidth capacity).getLsbD index.val
  rw [MAU.Inversion.SharedEEA.secondWordBit_get,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_reverse]
  simp only [index.isLt, decide_true, Bool.true_and]

lemma numeratorBit_get (capacity : Nat) (index : Fin capacity) (state : Raw capacity) :
    (numeratorBit capacity index).get state = (numerator state).val.testBit index.val := by
  change state.1.2.val.testBit
    (WireAddress.bitIndex (WireAddress.littleEndianWire index)).val = _
  rw [WireAddress.bitIndex_littleEndianWire]
  rfl

/-- The three suffix controls are C, N and W, preserving their original ordering. -/
def pointControlBit (capacity : Nat) : EncodedBit (encoding capacity) :=
  prodRightBit (Scanned.OutputCopy.encoding capacity) controlsEncoding
    (prodLeftBit .bool (.prod .bool .bool) boolBit)

/-- The original independent N bit that selects normal-point arithmetic. -/
def normalBit (capacity : Nat) : EncodedBit (encoding capacity) :=
  prodRightBit (Scanned.OutputCopy.encoding capacity) controlsEncoding
    (prodRightBit .bool (.prod .bool .bool) (prodLeftBit .bool .bool boolBit))

/-- The original arithmetic/fusion work bit W, retained separately from C and N. -/
def workBit (capacity : Nat) : EncodedBit (encoding capacity) :=
  prodRightBit (Scanned.OutputCopy.encoding capacity) controlsEncoding
    (prodRightBit .bool (.prod .bool .bool) (prodRightBit .bool .bool boolBit))

lemma pointControlBit_wire (capacity : Nat) :
    (pointControlBit capacity).wire.val = (Scanned.encoding capacity).width + capacity := rfl

lemma normalBit_wire (capacity : Nat) :
    (normalBit capacity).wire.val = (Scanned.encoding capacity).width + capacity + 1 := by
  change (Scanned.encoding capacity).width + capacity + (1 + 0) = _
  omega

lemma workBit_wire (capacity : Nat) :
    (workBit capacity).wire.val = (Scanned.encoding capacity).width + capacity + 2 := by
  change (Scanned.encoding capacity).width + capacity + (1 + (1 + 0)) = _
  omega

lemma pointControlBit_get (capacity : Nat) (state : Raw capacity) :
    (pointControlBit capacity).get state = state.2.1 := rfl

lemma normalBit_get (capacity : Nat) (state : Raw capacity) :
    (normalBit capacity).get state = state.2.2.1 := rfl

lemma workBit_get (capacity : Nat) (state : Raw capacity) :
    (workBit capacity).get state = state.2.2.2 := rfl

/-- Reduction, latch and native lowering use three actual existing scan-pool systems. -/
def reductionBit (capacity : Nat) : EncodedBit (encoding capacity) :=
  scanBit capacity (Scanned.addressBit capacity ⟨0, by
    unfold NumberTheory.SharedEEA.ScanMetadata.addressWidth
    omega⟩)

/-- The original first prefix-pool position used by the actual multiplier/control latch. -/
def latchBit (capacity : Nat) : EncodedBit (encoding capacity) :=
  scanBit capacity (Scanned.prefixBit capacity ⟨0, by
    unfold NumberTheory.SharedEEA.ScanMetadata.addressWidth
    omega⟩)

/-- The original conjunction-pool position used by the selected native lowering. -/
def loweringBit (capacity : Nat) : EncodedBit (encoding capacity) :=
  scanBit capacity (Scanned.conjunctionBit capacity)

lemma reductionBit_wire (capacity : Nat) :
    (reductionBit capacity).wire.val = (MAU.Inversion.SharedEEA.encoding capacity).width := rfl

lemma latchBit_wire (capacity : Nat) :
    (latchBit capacity).wire.val = (MAU.Inversion.SharedEEA.encoding capacity).width +
      NumberTheory.SharedEEA.ScanMetadata.addressWidth capacity := by
  change (MAU.Inversion.SharedEEA.encoding capacity).width +
    (NumberTheory.SharedEEA.ScanMetadata.addressWidth capacity + 0) = _
  rfl

lemma loweringBit_wire (capacity : Nat) :
    (loweringBit capacity).wire.val = (MAU.Inversion.SharedEEA.encoding capacity).width +
      2 * NumberTheory.SharedEEA.ScanMetadata.addressWidth capacity :=
  Scanned.conjunctionBit_wire capacity

/-- This names only the original caller-owned clean scan pool at the relevant boundary. -/
def CleanPool {capacity : Nat} (state : Raw capacity) : Prop :=
  state.1.1.2 = (0, (0, false))

lemma arithmetic_flags_clean (capacity : Nat) (state : Raw capacity) (clean : CleanPool state) :
    (reductionBit capacity).get state = false ∧ (latchBit capacity).get state = false ∧
      (loweringBit capacity).get state = false := by
  change state.1.1.2.1.getMsbD 0 = false ∧ state.1.1.2.2.1.getMsbD 0 = false ∧
    state.1.1.2.2.2 = false
  rw [show state.1.1.2 = (0, (0, false)) from clean]
  exact ⟨BitVec.getMsbD_zero, BitVec.getMsbD_zero, rfl⟩

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Frame
