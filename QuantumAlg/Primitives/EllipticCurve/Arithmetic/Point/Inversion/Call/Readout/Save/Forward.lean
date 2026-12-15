/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout.Save.Initial
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Call.Readout.Save.Recovered
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout

/-!
# Complete readouts reached by the genuine reused forward

The actual cleared normal label retains the saved physical word and the
original inverse X. Every Y bit is zero. Saving and reset preserve the
complete original pool and C/N/W; these facts supply the subsequent actual
same-mask multiplication feedback without a new execution hypothesis.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Call

noncomputable section

open EncodedBit EncodedBit.WindowLookup

variable (modulus capacity : Nat) (within : modulus.size ≤ capacity)
  (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
  (positive : 0 < (Frame.Field.lowWord modulus.size input).val)
  (bounded : (Frame.Field.lowWord modulus.size input).val < modulus)
  (value : Fin (2 ^ capacity))

/-- The complete saved A is retained at the original physical width. -/
lemma reused_forward_cleared_work1 :
    Frame.work1 (clearedNormal modulus capacity within
      input numerator flags positive bounded value) = value :=
  withSavedWord_work1 value _

/-- The actual reset supplies zero on every complete original Y position. -/
lemma reused_forward_cleared_numerator :
    Frame.numerator (clearedNormal modulus capacity within
      input numerator flags positive bounded value) = 0 := rfl

/-- The same original C/N/W tuple survives the save and complete reset. -/
lemma reused_forward_cleared_flags :
    (clearedNormal modulus capacity within
      input numerator flags positive bounded value).2 = flags :=
  savedNormal_flags modulus capacity within input numerator flags positive bounded value

/-- The complete inverse X read is unaffected by saving A and clearing Y. -/
lemma reused_forward_cleared_work2 (fullBounded : input.val < modulus) :
    Frame.work2 (clearedNormal modulus capacity within
      input numerator flags positive bounded value) =
      Normal.Readout.extendedInverse modulus capacity within input positive bounded := by
  have saved : Frame.work2 (savedNormal modulus capacity within
      input numerator flags positive bounded value) =
      Frame.work2 (Normal.Readout.output modulus capacity within
        input numerator flags positive bounded) := by
    apply Nat.FixedWidth.word_eq_of_testBit_eq
    intro index
    exact (Frame.work2Bit_get capacity index _).symm.trans
      ((resultSetConstant_observed
        (⟨WordPort.work1.bit capacity⟩ : Word (Frame.encoding capacity) capacity) value
        (Frame.work2Bit capacity index)
        (fun bit => WordPort.bit_ports_disjoint capacity .work1 .work2 (by decide) bit index)
        (Normal.Readout.output modulus capacity within
          input numerator flags positive bounded)).trans
        (Frame.work2Bit_get capacity index _))
  exact saved.trans
    (Normal.Readout.output_work2 modulus capacity within
      input numerator flags positive bounded fullBounded)

/-- Save and complete Y reset retain all three real arithmetic-pool zero flags. -/
lemma reused_forward_cleared_arithmeticFlags :
    (Frame.reductionBit capacity).get (clearedNormal modulus capacity within
      input numerator flags positive bounded value) = false ∧
    (Frame.latchBit capacity).get (clearedNormal modulus capacity within
      input numerator flags positive bounded value) = false ∧
    (Frame.loweringBit capacity).get (clearedNormal modulus capacity within
      input numerator flags positive bounded value) = false := by
  let original := Normal.Readout.output modulus capacity within
    input numerator flags positive bounded
  have pool : (clearedNormal modulus capacity within
      input numerator flags positive bounded value).1.1.2 = original.1.1.2 :=
    congrArg Prod.fst (withSavedWord_pool_flags value original)
  have actual := Normal.Readout.output_arithmeticFlags modulus capacity within
    input numerator flags positive bounded
  refine ⟨?_, ?_, ?_⟩
  · exact (congrArg (fun current : MAU.Inversion.SharedEEA.Scanned.Pool capacity =>
      current.1.getMsbD 0) pool).trans actual.1
  · exact (congrArg (fun current : MAU.Inversion.SharedEEA.Scanned.Pool capacity =>
      current.2.1.getMsbD 0) pool).trans actual.2.1
  · exact (congrArg (fun current : MAU.Inversion.SharedEEA.Scanned.Pool capacity =>
      current.2.2) pool).trans actual.2.2

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Call
