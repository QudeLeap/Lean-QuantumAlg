/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream.Arithmetic
import all QuantumAlg.Primitives.QFT.Semiclassical.Partner.Mathematics
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Source.Carrier

/-!
# Full modulus unit coordinates and the original native Fourier half-sum

The actual source images retain their canonical Nat residues, including
modulus one, even moduli and the full physical capacity. Both native branch
coefficients retain their exact complex phase and form the same shared
Fourier partner half-sum. These identities introduce no executable gates or
input conditions beyond the actual positive modulus [GN96, 9511007.tex:214-266].
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream

noncomputable section
open scoped BigOperators
open NormalizedVector EncodedBit.MeasuredUncompute
open QuantumFourierTransform.Semiclassical

/-- The same residue coordinate represents a mathematical unit without a fixed-word cast. -/
def unitSource (N : Nat) (positive : 0 < N) (seed : (ZMod N)ˣ) : Fin N := by
  letI : NeZero N := ⟨Nat.ne_of_gt positive⟩
  exact ⟨(seed : ZMod N).val, ZMod.val_lt (seed : ZMod N)⟩

/-- The canonical residue retains the complete unit label, including modulus one. -/
lemma unitSource_injective (N : Nat) (positive : 0 < N) :
    Function.Injective (unitSource N positive) := by
  let : NeZero N := ⟨Nat.ne_of_gt positive⟩
  intro first second same
  apply Units.ext
  apply ZMod.val_injective N
  exact congrArg Fin.val same

/-- The real internally prepared residue is exactly the identity unit. -/
lemma unitSource_one (N : Nat) (positive : 0 < N) :
    (unitSource N positive 1).val = 1 % N :=
  ZMod.val_one_eq_one_mod N

/-- Each actual addressed source image is the unchanged abstract unit multiplication. -/
lemma movedSource_unit (N : Nat) (positive : 0 < N) (unit seed : (ZMod N)ˣ)
    (index : Nat) (bit : Fin 2) :
    movedSource N positive unit index bit (unitSource N positive seed) =
      unitSource N positive ((if bit = 0 then 1 else unit ^ (2 ^ index : Nat)) * seed) := by
  fin_cases bit
  · change unitSource N positive seed = unitSource N positive (1 * seed)
    rw [one_mul]
  · apply Fin.ext
    change ((unit ^ (2 ^ index : Nat) : (ZMod N)ˣ) : ZMod N).val *
        (seed : ZMod N).val % N =
      (((unit ^ (2 ^ index : Nat)) * seed : (ZMod N)ˣ) : ZMod N).val
    exact (ZMod.val_mul ((unit ^ (2 ^ index : Nat) : (ZMod N)ˣ) : ZMod N)
      (seed : ZMod N)).symm

/-- The same native stage has the ordinary two half-sum coefficients. -/
lemma stageCoefficient_halfsum (feedback : Complex) (measured bit : Fin 2) :
    stageCoefficient 1 feedback measured bit =
      (2 : Complex)⁻¹ * (if bit = 0 then 1 else (-1 : Complex) ^ measured.val * feedback) := by
  fin_cases measured <;> fin_cases bit <;>
    simp [stageCoefficient, Gate.HOp, UnitaryOperator.coe_ofMatrix, character,
      finTwoEquiv, invSqrt2_mul_self]

/-- Both real native branches retain their exact phase and form one shared partner half-sum. -/
lemma unitStage_halfSum (N : Nat) [NeZero N] (unit seed : (ZMod N)ˣ)
    (feedback : Complex) (measured : Fin 2) :
    (∑ bit : Fin 2, stageCoefficient 1 feedback measured bit •
        (NormalizedVector.ket (R := Recycling.Carrier.units N)
          ((if bit = 0 then 1 else unit) * seed) :
          HilbertVector (Recycling.Carrier.units N))) =
      HilbertOperator.applyVec
        (Partner.halfSum (UnitaryOperator.ofPerm (R := Recycling.Carrier.units N)
          (Equiv.mulLeft unit).symm : HilbertOperator (Recycling.Carrier.units N))
          feedback measured)
        (NormalizedVector.ket (R := Recycling.Carrier.units N) seed :
          HilbertVector (Recycling.Carrier.units N)) := by
  have translated := UnitaryOperator.ofPerm_applyVec_ket (R := Recycling.Carrier.units N)
    (Equiv.mulLeft unit).symm seed
  change HilbertOperator.applyVec
      (UnitaryOperator.ofPerm (R := Recycling.Carrier.units N)
        (Equiv.mulLeft unit).symm :
        HilbertOperator (Recycling.Carrier.units N))
      (NormalizedVector.ket (R := Recycling.Carrier.units N) seed :
          HilbertVector (Recycling.Carrier.units N)) =
      (NormalizedVector.ket (R := Recycling.Carrier.units N)
        (unit * seed) : HilbertVector (Recycling.Carrier.units N))
    at translated
  rw [Fin.sum_univ_two]
  simp only [stageCoefficient_halfsum, ite_true, one_mul,
    show ¬(1 : Fin 2) = 0 by decide, ite_false]
  rw [Partner.halfSum, HilbertOperator.smul_applyVec, HilbertOperator.add_applyVec,
    HilbertOperator.one_applyVec, HilbertOperator.smul_applyVec, translated]
  rw [smul_add, smul_smul, mul_one]

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream
