/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Core
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Seeded
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Wires
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Address
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Boundary
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Frame
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.WidthPlacement
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Registers
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Registers.Coordinates

/-!
# The complete original scan pool after the actual small seed

Every capacity prefix bit is either a selected intrinsic source bit or an
unchanged bit of the real blank complement. The same seeded label therefore
has both entire scan words and the conjunction system clear. The supplied
X, Y and C/N/W remain arbitrary; no second initialization is performed.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Normal

namespace Readout

noncomputable section

open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentWidthPlacement

private lemma prefix_get (capacity : Nat) (state : Frame.Raw capacity)
    (index : Fin (NumberTheory.SharedEEA.ScanMetadata.addressWidth capacity)) :
    (Frame.scanBit capacity (Scanned.prefixBit capacity index)).get state =
      state.1.1.2.2.1.getMsbD index.val :=
  (Frame.scanBit_get capacity (Scanned.prefixBit capacity index) state).trans
    (Scanned.prefixBit_get capacity index state.1.1)

private lemma prefix_outside {small capacity : Nat} (within : small ≤ capacity)
    (index : Fin (NumberTheory.SharedEEA.ScanMetadata.addressWidth capacity))
    (before : index.val < capacity.size - small.size) :
    (Frame.scanBit capacity (Scanned.prefixBit capacity index)).wire ∉
      Set.range (subsystem within).wires := by
  rintro ⟨original, same⟩
  have position := congrArg Fin.val same
  rw [Frame.scanBit_wire, Scanned.prefixBit_wire] at position
  change (frameWires within original).val =
    (SharedEEA.encoding capacity).width + (capacity.size + 1) + index.val at position
  have bound : index.val < capacity.size + 1 := index.isLt
  obtain ⟨source, mapped⟩ := Wires.prefix_pool_image within original (by omega) (by omega)
  have numeric := mapped.trans position
  have value := binaryWord_value (Nat.add_le_add_right (Nat.size_le_size within) 1) source
  omega

private lemma selected_prefix_zero {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) (clean : SelectedCleanPool within state)
    (index : Fin (NumberTheory.SharedEEA.ScanMetadata.addressWidth capacity))
    (selected : capacity.size - small.size ≤ index.val) :
    (Frame.scanBit capacity (Scanned.prefixBit capacity index)).get state = false := by
  have widthBound := Nat.size_le_size within
  have indexBound : index.val < capacity.size + 1 := index.isLt
  let original : Fin (small.size + 1) := ⟨index.val - (capacity.size - small.size), by omega⟩
  have actual := clean.prefixWord original
  have position : capacity.size + 1 - (small.size + 1) + original.val = index.val := by
    dsimp only [original]
    omega
  rw [position] at actual
  exact (prefix_get capacity state index).trans actual

private lemma assemble_prefix_zero {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) (source : ControlledResidentFrame.Data small)
    (sourcePool : source.1.1.2 = (0, (0, false)))
    (index : Fin (NumberTheory.SharedEEA.ScanMetadata.addressWidth capacity))
    (clean : (Frame.scanBit capacity (Scanned.prefixBit capacity index)).get state = false) :
    (Frame.scanBit capacity (Scanned.prefixBit capacity index)).get
      (assemble within source (complement within state)) = false := by
  by_cases selected : capacity.size - small.size ≤ index.val
  · apply selected_prefix_zero within _ _ index selected
    apply Point.Inversion.Call.selectedCleanPool_of_source within
    rw [Point.Inversion.Call.source_assemble]
    exact sourcePool
  · exact (outside_assemble within state source
      (Frame.scanBit capacity (Scanned.prefixBit capacity index))
      (prefix_outside within index (by omega))).trans clean

variable (modulus capacity : Nat) (within : modulus.size ≤ capacity)
  (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)

/-- Every actual capacity prefix bit is zero in the same complete seed output. -/
lemma seeded_prefix_zero
    (index : Fin (NumberTheory.SharedEEA.ScanMetadata.addressWidth capacity)) :
    (Frame.scanBit capacity (Scanned.prefixBit capacity index)).get
      (seeded modulus capacity within input numerator flags) = false := by
  apply assemble_prefix_zero within (blank capacity input numerator flags) _ rfl index
  exact (prefix_get capacity (blank capacity input numerator flags) index).trans
    BitVec.getMsbD_zero

/-- The real seed's selected zeros and untouched blank complement clear the complete scan pool. -/
lemma seeded_cleanPool :
    Frame.CleanPool (seeded modulus capacity within input numerator flags) := by
  change (seeded modulus capacity within input numerator flags).1.1.2 = (0, (0, false))
  apply Prod.ext
  · apply BitVec.eq_of_getMsbD_eq
    intro index bound
    have actual := seeded_address_zero modulus capacity within input numerator flags ⟨index, bound⟩
    exact ((Point.Inversion.Call.address_get capacity
      (seeded modulus capacity within input numerator flags)
      ⟨index, bound⟩).symm.trans actual).trans
        (BitVec.getMsbD_zero (w := capacity.size + 1) (i := index)).symm
  · apply Prod.ext
    · apply BitVec.eq_of_getMsbD_eq
      intro index bound
      have actual := seeded_prefix_zero modulus capacity within input numerator flags ⟨index, bound⟩
      exact ((prefix_get capacity (seeded modulus capacity within input numerator flags)
        ⟨index, bound⟩).symm.trans actual).trans
          (BitVec.getMsbD_zero (w := capacity.size + 1) (i := index)).symm
    · exact (seeded_selectedCleanPool modulus capacity within input numerator flags).conjunction

end

end Readout

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Normal
