/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Density
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Inactive.Seeded
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Normal.Label

/-!
# The real normal toggle supplies both original numerical multiplication sectors

The independent prime field and original canonical X/Y give the active
coprime residue domain only when the actual toggle selects nonzero X.
False N uses the unchanged native seed, including arbitrary high bits in
its complete scratch invariants. No caller supplies a Call execution law.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
namespace Multiplication

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Parameters params capacity ctx)

/-- The actual normal child derives its subsequent multiplication input domain internally. -/
lemma sparse_multiplication_normal_seed_domain
    (prime : (Arithmetic.Sparse.modulus params).Prime)
    (input numerator : Fin (2 ^ capacity)) (control work : Bool) (address : Window.Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params) :
    numericalDomain physical
      (Chain.Normal.step capacity
        (Window.Enable.step capacity physical.stream physical.width physical.widthBound
          (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
            physical.inversionWithin input numerator (control, (false, work)), (address, 0)))) := by
  rw [Window.Normal.step_enabled_seed, Bool.false_xor]
  cases selected : (Window.Control.digitEnabled capacity physical.stream physical.width
      physical.widthBound
      (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
        physical.inversionWithin input numerator (control, (false, work)), (address, 0)) &&
      !decide (input = 0)) with
  | false =>
    obtain ⟨cleanA, flags, normal, pool, internalControl⟩ :=
      sparse_multiplication_inactive_seeded_properties (Arithmetic.Sparse.modulus params) capacity
        physical.inversionWithin (Phase.Enable.capacity_pos params physical.within)
        input numerator control work (address, 0) physical.stream physical.width physical.widthBound
    exact Or.inr ⟨cleanA, flags, normal, pool, internalControl⟩
  | true =>
    have nonzero : input.val ≠ 0 := by
      intro zero
      have same : input = 0 := Fin.ext zero
      simp only [same, decide_true, Bool.not_true, Bool.and_false] at selected
      contradiction
    let data : Division.OrdinaryInput params capacity :=
      { within := physical.within
        input := input
        numerator := numerator
        flags := (control, (true, work))
        positive := Nat.pos_of_ne_zero nonzero
        bounded := inputBound
        numeratorBound := numeratorBound
        coprime := (Nat.coprime_of_lt_prime nonzero inputBound prime).symm }
    exact Or.inl ⟨data, (address, 0), rfl, rfl⟩

end
end Multiplication
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
