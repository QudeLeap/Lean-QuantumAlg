/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout.Save.Zero
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Reused.Payload
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Address

/-!
# Complete numerical payloads after the actual fresh backward

The original denominator returns on every physical Work2 position. The
complete saved A survives with its original intrinsic orientation, and
the measured reset's complete zero numerator remains zero. No high bit,
reset outcome, source tail or complement is replaced by a new premise.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Call

noncomputable section

open EncodedBit EncodedBit.WindowLookup
open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentWidthPlacement

private lemma withSavedWord_work1 {capacity : Nat} (value : Fin (2 ^ capacity))
    (state : Frame.Raw capacity) : Frame.work1 (withSavedWord value state) = value := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  exact (Frame.work1Bit_get capacity index _).symm.trans
    (resultSetConstant_get
      (⟨WordPort.work1.bit capacity⟩ : Word (Frame.encoding capacity) capacity)
      (WordPort.bit_index_injective capacity .work1) value state index)

private lemma source_second_bit {small capacity : Nat} (within : small ≤ capacity)
    (state : Frame.Raw capacity) (index : Fin small) :
    (Frame.work2Bit capacity ⟨index.val, by have bound := index.isLt; omega⟩).get state =
      (Frame.work2Bit small index).get (Readout.source within state) := by
  have actual := Readout.secondWord_source_get within ⟨index.val, by omega⟩ state
  have position : extendedWord within ⟨index.val, by omega⟩ =
      (⟨index.val, by have bound := index.isLt; omega⟩ : Fin (capacity + 3)) :=
    Fin.ext (extendedWord_payload within index)
  rw [position] at actual
  exact actual.symm.trans (SharedEEA.secondWordBit_get small ⟨index.val, by omega⟩ _).symm

variable (modulus capacity : Nat) (within : modulus.size ≤ capacity)
  (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
  (positive : 0 < (Frame.Field.lowWord modulus.size input).val)
  (bounded : (Frame.Field.lowWord modulus.size input).val < modulus)
  (value : Fin (2 ^ capacity))

/-- Fresh backward retains the same complete saved value, including all unselected high bits. -/
lemma recoveredNormal_work1 :
    Frame.work1 (recoveredNormal modulus capacity within
      input numerator flags positive bounded value) = value := by
  exact (reusedInitial_assemble_work1 modulus capacity within
    (Frame.Field.lowWord modulus.size input) _ (0, (0, false)) _).trans
      (withSavedWord_work1 value _)

/-- The genuine full reset, not a low-word approximation, supplies zero on every Y bit. -/
lemma recoveredNormal_numerator :
    Frame.numerator (recoveredNormal modulus capacity within
      input numerator flags positive bounded value) = 0 :=
  reusedInitial_assemble_numerator modulus capacity within
    (Frame.Field.lowWord modulus.size input) _ (0, (0, false)) _ rfl

/-- The original C/N/W values return beside the exact reset complement. -/
lemma recoveredNormal_flags :
    (recoveredNormal modulus capacity within
      input numerator flags positive bounded value).2 = flags :=
  (reusedInitial_assemble_flags modulus capacity within
    (Frame.Field.lowWord modulus.size input) _ (0, (0, false)) _).trans
      (savedNormal_flags modulus capacity within input numerator flags positive bounded value)

/-- Fresh backward restores the original denominator on the entire physical capacity. -/
lemma recoveredNormal_work2 :
    Frame.work2 (recoveredNormal modulus capacity within
      input numerator flags positive bounded value) = input := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  by_cases low : index.val < modulus.size
  · have actual := source_second_bit within
      (recoveredNormal modulus capacity within input numerator flags positive bounded value)
      ⟨index.val, low⟩
    rw [Frame.work2Bit_get, Frame.work2Bit_get] at actual
    change _ = (Frame.work2 (Readout.source within (assemble within _ _))).val.testBit
      index.val at actual
    rw [source_assemble, reusedInitial_work2] at actual
    exact actual.trans (Frame.Field.lowWord_testBit modulus.size input ⟨index.val, low⟩)
  · have retained := Normal.Readout.outside_assemble within
      (clearedNormal modulus capacity within input numerator flags positive bounded value)
      (ControlledResidentReuse.initial modulus (Frame.Field.lowWord modulus.size input)
        (Readout.savedA within
          (clearedNormal modulus capacity within input numerator flags positive bounded value))
        (0, (0, false))
        (clearedNormal modulus capacity within input numerator flags positive bounded value).2)
      (Frame.work2Bit capacity index)
      (Normal.Readout.Wires.second_high_outside within index (by omega))
    have saved := resultSetConstant_observed
      (⟨WordPort.work1.bit capacity⟩ : Word (Frame.encoding capacity) capacity) value
      (Frame.work2Bit capacity index)
      (fun bit => WordPort.bit_ports_disjoint capacity .work1 .work2 (by decide) bit index)
      (Normal.Readout.output modulus capacity within input numerator flags positive bounded)
    have original := Normal.Readout.output_outside modulus capacity within input numerator flags
      positive bounded (Frame.work2Bit capacity index)
      (Normal.Readout.Wires.second_high_outside within index (by omega))
    have composed := retained.trans (saved.trans original)
    rw [Frame.work2Bit_get, Frame.work2Bit_get, Normal.Readout.blank_work2] at composed
    exact composed

/-- The original complete address supplies the absent temporary enable before restoration. -/
lemma recoveredNormal_address_zero
    (index : Fin (NumberTheory.SharedEEA.ScanMetadata.addressWidth capacity)) :
    (Frame.scanBit capacity (Scanned.addressBit capacity index)).get
      (recoveredNormal modulus capacity within input numerator flags positive bounded value) =
        false := by
  apply reusedInitial_assemble_address_zero modulus capacity within
    (Frame.Field.lowWord modulus.size input) _ _ index
  have pool := congrArg (fun retained : Pool capacity × Frame.Controls => retained.1)
    (withSavedWord_pool_flags value
      (Normal.Readout.output modulus capacity within input numerator flags positive bounded))
  dsimp only at pool
  rw [address_get]
  change (withSavedWord value
    (Normal.Readout.output modulus capacity within
      input numerator flags positive bounded)).1.1.2.1.getMsbD index.val = false
  rw [pool]
  exact (address_get capacity _ index).symm.trans
    (normal_output_address_zero modulus capacity within
      input numerator flags positive bounded index)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Call
