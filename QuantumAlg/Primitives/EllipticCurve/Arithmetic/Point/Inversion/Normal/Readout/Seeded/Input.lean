/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Core
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Wires
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Readout
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Seeded

/-!
# Complete X and initial source fields after the actual seed

The low X bits come from the genuine intrinsic initial label, while high X
bits come from the same original blank complement. The equality preserves
the entire supplied word without a numerical or field-width restriction.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Normal

namespace Readout

noncomputable section

open EncodedBit
open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentWidthPlacement

variable (modulus capacity : Nat) (within : modulus.size ≤ capacity)
  (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)

/-- The actual seed retains every X bit, including all positions outside the intrinsic source. -/
lemma seeded_work2 : Frame.work2 (seeded modulus capacity within input numerator flags) = input
  := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  by_cases low : index.val < modulus.size
  · have actual := source_read within
      (ControlledResidentReuse.WidthPlacement.registerBit modulus.size
        (SharedEEA.secondWordBit modulus.size ⟨index.val, by omega⟩))
      (seeded modulus capacity within input numerator flags)
    have lens := secondWord_lens within ⟨index.val, by omega⟩
    have position : extendedWord within ⟨index.val, by omega⟩ =
        (⟨index.val, by have bound := index.isLt; omega⟩ : Fin (capacity + 3)) :=
      Fin.ext (extendedWord_payload within ⟨index.val, low⟩)
    rw [position] at lens
    rw [lens, seeded_source] at actual
    change (Frame.work2Bit modulus.size ⟨index.val, low⟩).get
        (ControlledResident.initial modulus (Frame.Field.lowWord modulus.size input)
          (Frame.Field.lowWord modulus.size numerator) (0, (0, false)) flags) =
      (Frame.work2Bit capacity index).get
        (seeded modulus capacity within input numerator flags) at actual
    have initialValue : Frame.work2
        (ControlledResident.initial modulus (Frame.Field.lowWord modulus.size input)
          (Frame.Field.lowWord modulus.size numerator) (0, (0, false)) flags) =
        Frame.Field.lowWord modulus.size input :=
      ControlledResident.initial_value modulus (Frame.Field.lowWord modulus.size input)
        (Frame.Field.lowWord modulus.size numerator) (0, (0, false)) flags
    rw [Frame.work2Bit_get, Frame.work2Bit_get, initialValue] at actual
    exact actual.symm.trans
      (Frame.Field.lowWord_testBit modulus.size input ⟨index.val, low⟩)
  · have actual := outside_assemble within (blank capacity input numerator flags)
      (ControlledResident.initial modulus (Frame.Field.lowWord modulus.size input)
        (Frame.Field.lowWord modulus.size numerator) (0, (0, false)) flags)
      (Frame.work2Bit capacity index) (Wires.second_high_outside within index (by omega))
    rw [Frame.work2Bit_get, Frame.work2Bit_get, blank_work2] at actual
    exact actual

/-- Every source register bit is the real seeded initial field, independently of saved numerator. -/
lemma seeded_register (bit : EncodedBit (SharedEEA.encoding modulus.size)) :
    (carrierBit within (ControlledResidentReuse.WidthPlacement.registerBit modulus.size bit)).get
        (seeded modulus capacity within input numerator flags) =
      bit.get (ControlledResident.initial modulus (Frame.Field.lowWord modulus.size input)
        0 (0, (0, false)) flags).1.1.1 := by
  have actual := source_read within
    (ControlledResidentReuse.WidthPlacement.registerBit modulus.size bit)
    (seeded modulus capacity within input numerator flags)
  rw [seeded_source] at actual
  exact actual.symm

end

end Readout

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Normal
