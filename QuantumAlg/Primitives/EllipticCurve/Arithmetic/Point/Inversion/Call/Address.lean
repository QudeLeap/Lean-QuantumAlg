/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Reused.Payload
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout

/-!
# Capacity address bits across intrinsic EEA placement

Each real capacity address bit is either a selected source address or a
retained complement bit. This distinction also applies to the physical
second address bit used for the point-call enable. A selected clean pool
and the actual retained value determine its readout in either case.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Call

noncomputable section

open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentWidthPlacement

/-- Read the actual capacity address lens at its original physical position. -/
lemma address_get (capacity : Nat) (state : Frame.Raw capacity)
    (index : Fin (NumberTheory.SharedEEA.ScanMetadata.addressWidth capacity)) :
    (Frame.scanBit capacity (Scanned.addressBit capacity index)).get state =
      state.1.1.2.1.getMsbD index.val :=
  (Frame.scanBit_get capacity (Scanned.addressBit capacity index) state).trans
    (Scanned.addressBit_get capacity index state.1.1)

/-- Selected-pool zero applies exactly on the shifted suffix of the real capacity address. -/
lemma selected_address_zero {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) (clean : SelectedCleanPool within state)
    (index : Fin (NumberTheory.SharedEEA.ScanMetadata.addressWidth capacity))
    (selected : capacity.size - small.size ≤ index.val) :
    (Frame.scanBit capacity (Scanned.addressBit capacity index)).get state = false := by
  have widthBound := Nat.size_le_size within
  have indexBound : index.val < capacity.size + 1 := index.isLt
  let original : Fin (small.size + 1) := ⟨index.val - (capacity.size - small.size), by omega⟩
  have actual := clean.address original
  have position : capacity.size + 1 - (small.size + 1) + original.val = index.val := by
    dsimp only [original]
    omega
  rw [position] at actual
  exact (address_get capacity state index).trans actual

/-- A reassembled zero source address preserves an originally zero capacity address bit. -/
lemma assemble_address_zero {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) (source : ControlledResidentFrame.Data small)
    (sourcePool : source.1.1.2 = (0, (0, false)))
    (index : Fin (NumberTheory.SharedEEA.ScanMetadata.addressWidth capacity))
    (clean : (Frame.scanBit capacity (Scanned.addressBit capacity index)).get state = false) :
    (Frame.scanBit capacity (Scanned.addressBit capacity index)).get
      (assemble within source (complement within state)) = false := by
  by_cases selected : capacity.size - small.size ≤ index.val
  · apply selected_address_zero within _ _ index selected
    apply selectedCleanPool_of_source within
    rw [source_assemble]
    exact sourcePool
  · exact (Normal.Readout.outside_assemble within state source
      (Frame.scanBit capacity (Scanned.addressBit capacity index))
      (Normal.Readout.Wires.address_outside within index (by omega))).trans clean

/-- Every real normal-output address bit is zero, including bits beyond its intrinsic source. -/
lemma normal_output_address_zero (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (positive : 0 < (Frame.Field.lowWord modulus.size input).val)
    (bounded : (Frame.Field.lowWord modulus.size input).val < modulus)
    (index : Fin (NumberTheory.SharedEEA.ScanMetadata.addressWidth capacity)) :
    (Frame.scanBit capacity (Scanned.addressBit capacity index)).get
      (Normal.Readout.output modulus capacity within input numerator flags positive bounded) =
        false := by
  by_cases selected : capacity.size - modulus.size.size ≤ index.val
  · exact selected_address_zero within _
      (Normal.Readout.output_selectedCleanPool modulus capacity within input numerator flags
        positive bounded) index selected
  · have actual := Normal.Readout.output_outside modulus capacity within input numerator flags
      positive bounded (Frame.scanBit capacity (Scanned.addressBit capacity index))
      (Normal.Readout.Wires.address_outside within index (by omega))
    exact actual.trans ((address_get capacity
      (Normal.Readout.blank capacity input numerator flags) index).trans BitVec.getMsbD_zero)

/-- The actual reused backward's initial source has zero address and retains outside zeros. -/
lemma reusedInitial_assemble_address_zero
    (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input : Fin (2 ^ modulus.size)) (state : Frame.Raw capacity)
    (flags : ControlledResidentFrame.Flags)
    (index : Fin (NumberTheory.SharedEEA.ScanMetadata.addressWidth capacity))
    (clean : (Frame.scanBit capacity (Scanned.addressBit capacity index)).get state = false) :
    (Frame.scanBit capacity (Scanned.addressBit capacity index)).get
      (assemble within (ControlledResidentReuse.initial modulus input
        (Readout.savedA within state) (0, (0, false)) flags)
          (complement within state)) = false :=
  assemble_address_zero within state _
    (reusedInitial_pool modulus input (Readout.savedA within state) (0, (0, false)) flags)
    index clean

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Call
