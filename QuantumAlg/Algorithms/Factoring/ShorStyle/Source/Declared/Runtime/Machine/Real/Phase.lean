/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Semantics
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Probability

/-!
# Recoverable order mass on the actual capacity-sized phase register

The odd semiprime argument uses the lower width bound alone. At any permitted
capacity the same declared XOR query has the original general Fourier law
at depth twice that capacity. The source calculation uses the modulus
bit length only in the totient bound.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityQuery

open OrderFinding

noncomputable section

/-- A stored legal modulus fits the actual phase register's continued-fraction precision. -/
lemma phase_bound {N width : Nat} (bounds : RegisterBounds N width) :
    N ^ 2 ≤ 2 ^ (2 * width) := by
  calc
    N ^ 2 ≤ (2 ^ width) ^ 2 := Nat.pow_le_pow_left bounds.register_fits 2
    _ = 2 ^ (width * 2) := (pow_mul 2 width 2).symm
    _ = 2 ^ (2 * width) := by rw [Nat.mul_comm width 2]

/-- The original odd semiprime source floor holds for the fixed capacity's own Fourier law. -/
lemma outcome_recoverable_ge {N width : Nat}
    (model : NumberTheory.Factoring.SemiprimeFactorModel N)
    (odd : ¬ Even N) (bounds : RegisterBounds N width)
    (base : Fin (2 ^ width)) (unit : (ZMod N)ˣ)
    (decodedBase : base.val = Probability.sampledBase unit) :
    ENNReal.ofReal ((1 : Real) / (3 * (modulusBits N : Real))) ≤
      (DeclaredSource.outcomePMF bounds (2 * width) base).toOuterMeasure
        {outcome | ShorSourceJoint.NativeRecoverableOutcome unit (orderOf unit) outcome} := by
  let input := Probability.Input.ofSemiprimeModel model
  let orderInput := Probability.sampledOrderInput input unit
  let oracle : ModExpOracleAccess N (Probability.sampledBase unit) (2 * width) width :=
    { modulus_pos := bounds.modulus_pos, register_fits := bounds.register_fits }
  have sameOracle :
      OrderFinding.Native.sourceOutcomePMF (bounds.access (2 * width) base) =
        OrderFinding.Native.sourceOutcomePMF oracle :=
    Probability.nativeSourcePMF_eq_of_base_eq decodedBase _ _
  have orderBound := input_order_lt_modulus orderInput
  have scaledError : ((orderOf unit : Nat) : Real) ^ 2 < (2 : Real) ^ (2 * width) :=
    publicRegisterBound_implies_scaledError_of_order_lt_modulus orderBound (phase_bound bounds)
  have modulusLarge : 12 ≤ N :=
    le_trans (by norm_num : 12 ≤ 15) (model.modulus_ge_fifteen_of_not_even odd)
  have largeRegister : 12 * orderOf unit ≤ 2 ^ (2 * width) :=
    largeRegister_of_publicRegisterBound_of_modulus_ge_twelve modulusLarge orderBound
      (phase_bound bounds)
  have sourceBound := ShorSourceJoint.SourceAnalysis.sourceOutputSuccessLowerBound_of_scaledError
    orderInput scaledError largeRegister
  have bornEq := ShorSourceJoint.SourceNativeEndpoint.nativeRecoverableMass_eq_sourceSuccessMass
    orderInput oracle
  rw [Probability.unitOfCoprime_sampledBase_eq input unit] at sourceBound bornEq
  rw [DeclaredSource.outcomePMF_eq_native, sameOracle, bornEq]
  exact ENNReal.ofReal_le_ofReal
    ((Probability.orderFindingFloor_ge_one_over_three_bitlength input unit).trans sourceBound)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityQuery
