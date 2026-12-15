/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.KeyAverage
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Program.KeyAverage.Facts
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.KeyAverage.Inputs
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Success

/-! # The original calibrated ordered-key result on the borrowed-modulus RSA execution -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime.GenericKey

open Execution EkeraHastadStyle.Canonical

noncomputable section

variable [Configuration] (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (environment : Model.Environment)

private abbrev Pair := QuantumAlg.RSA.RSAKeyPairBits

private def exceptional {width : Nat} (pair : Pair width) : Prop :=
  2 ^ QuantumAlg.RSA.GeneratorOrder.gcdLossBits width ≤ Nat.gcd (pair.p - 1) (pair.q - 1)

variable {width : Nat} {Reference : Register}
  (inputs : Pair width → OracleInput .empty base Reference)

private def rawKeyBranch (count : Nat) (pair : Pair width) :
    PMF (LatticeBatchRecoveryOutput.OutputShape pair.modulus).Value :=
  (borrowedRun base noQuantum pair.modulus count).outputDistribution
    environment (inputWithModulus base pair.modulus (inputs pair))

private def keyBranch (count : Nat) (pair : Pair width) : PMF (Nat × Nat × Option Nat) :=
  (rawKeyBranch base noQuantum environment inputs count pair).map fun output =>
    (pair.p, pair.q, NativeRetrySelection.decodeFactor output)

/-- Generate the original ordered key once and execute the paid program for that modulus. -/
def keygenOutputDistribution (populated : Nonempty (Pair width)) (count : Nat) :
    PMF (Nat × Nat × Option Nat) :=
  (QuantumAlg.RSA.RSAKeyGenBits width populated).bind
    (keyBranch base noQuantum environment inputs count)

private lemma good_branch_success (effective : QuantumAlg.RSA.GeneratorOrder.effectiveCutoffBits
    ≤ width) (count : Nat) (pair : Pair width) (good : ¬ exceptional pair) :
    1 - NativeFiniteRetry.Calibration.batchFailure width ^ count ≤
      (keyBranch base noQuantum environment inputs count pair).toOuterMeasure
        Program.KeyAverage.successEvent := by
  let actual := rawKeyBranch base noQuantum environment inputs count pair
  let key : GoodKeyModel pair.modulus :=
    ⟨width, pair, rfl, effective, Nat.lt_of_not_ge good⟩
  let caller := borrowedContext base pair.modulus
  let empty := borrowedContext_empty base noQuantum pair.modulus
  let modulus := borrowedModulus base pair.modulus
  let initial := inputWithModulus base pair.modulus (inputs pair)
  have admitted := inputWithModulus_admitted base pair.modulus (inputs pair)
  have legal (word : CShape.Word (modulusBits pair.modulus))
      (supported : CShape.Value.optionSome word ∈ actual.support) :
      word.toNat = pair.p ∨ word.toNat = pair.q := by
    obtain ⟨divides, greater, smaller⟩ := run_some_sound caller empty modulus
      (inputOfKeyPair pair) count environment initial admitted word supported
    simpa only [GoodKeyModel.semiprime_leftFactor, GoodKeyModel.semiprime_rightFactor, key]
      using key.semiprime.nontrivial_factor_eq_declared divides greater smaller
  have event := decoded_success_of_supported_factors pair.modulus pair.p pair.q actual legal
  have successful := run_successProbability_ge caller empty modulus
    (inputOfKeyPair pair) count environment initial admitted key
  exact successful.trans_eq event.symm

private lemma keygen_success_ge_loss (populated : Nonempty (Pair width))
    (effective : QuantumAlg.RSA.GeneratorOrder.effectiveCutoffBits ≤ width)
    (count : Nat) (retryLoss : ENNReal)
    (perKey : ∀ pair, ¬ exceptional pair → 1 - retryLoss ≤
      (keyBranch base noQuantum environment inputs count pair).toOuterMeasure
        Program.KeyAverage.successEvent) :
    1 - (ENNReal.ofReal (QuantumAlg.RSA.GeneratorOrder.keyFailureBound width) + retryLoss) ≤
      (keygenOutputDistribution base noQuantum environment inputs
        populated count).toOuterMeasure Program.KeyAverage.successEvent := by
  let distribution := QuantumAlg.RSA.RSAKeyGenBits width populated
  let failed := ENNReal.ofReal (QuantumAlg.RSA.GeneratorOrder.keyFailureBound width)
  have goodMass : 1 - failed ≤ distribution.toOuterMeasure {pair | ¬ exceptional pair} :=
    Program.KeyAverage.rsaMeasuredKeyAverage_goodKeyMass_ge width populated effective
  have branches := PMF.bind_eventProbability_ge_goodMass_mul distribution
    (keyBranch base noQuantum environment inputs count) exceptional
    (fun output => output ∈ Program.KeyAverage.successEvent) (1 - retryLoss) perKey
  exact Program.KeyAverage.rsaMeasuredKeyAverage_successFloor_of_goodMass_lower
    failed retryLoss _ _ goodMass branches

/-- The original exceptional-key loss is charged once, outside the actual batch retry. -/
lemma keygen_success_ge_rounds (populated : Nonempty (Pair width))
    (effective : QuantumAlg.RSA.GeneratorOrder.effectiveCutoffBits ≤ width)
    (count : Nat) :
    1 - (ENNReal.ofReal (QuantumAlg.RSA.GeneratorOrder.keyFailureBound width) +
      NativeFiniteRetry.Calibration.batchFailure width ^ count) ≤
      (keygenOutputDistribution base noQuantum environment inputs
        populated count).toOuterMeasure Program.KeyAverage.successEvent :=
  keygen_success_ge_loss base noQuantum environment inputs populated effective count _
    (fun pair good => good_branch_success base noQuantum environment inputs
      effective count pair good)

private lemma rawKeyBranch_some_sound (count : Nat) (pair : Pair width)
    (word : CShape.Word (modulusBits pair.modulus))
    (supported : CShape.Value.optionSome word ∈
      (rawKeyBranch base noQuantum environment inputs count pair).support) :
    word.toNat = pair.p ∨ word.toNat = pair.q := by
  let caller := borrowedContext base pair.modulus
  let empty := borrowedContext_empty base noQuantum pair.modulus
  let modulus := borrowedModulus base pair.modulus
  let initial := inputWithModulus base pair.modulus (inputs pair)
  have admitted := inputWithModulus_admitted base pair.modulus (inputs pair)
  obtain ⟨divides, greater, smaller⟩ := run_some_sound caller empty modulus
    (inputOfKeyPair pair) count environment initial admitted word supported
  exact (semiprimeOfKeyPair pair).nontrivial_factor_eq_declared divides greater smaller

/-- Every supported factor comes from its own ordered key, including exceptional keys. -/
lemma keygenOutput_some_sound (populated : Nonempty (Pair width)) (count : Nat)
    {p q factor : Nat}
    (present : (p, q, some factor) ∈
      (keygenOutputDistribution base noQuantum environment inputs populated count).support) :
    factor = p ∨ factor = q := by
  rw [keygenOutputDistribution, PMF.mem_support_bind_iff] at present
  obtain ⟨pair, _, branchMember⟩ := present
  rw [keyBranch, PMF.mem_support_map_iff] at branchMember
  obtain ⟨output, outputMember, outputEq⟩ := branchMember
  have leftEq : pair.p = p := congrArg Prod.fst outputEq
  have rightEq : pair.q = q := congrArg (fun result => result.2.1) outputEq
  have factorEq : NativeRetrySelection.decodeFactor output = some factor :=
    congrArg (fun result => result.2.2) outputEq
  cases output with
  | optionNone => cases factorEq
  | optionSome word =>
      have valueEq : word.toNat = factor := Option.some.inj factorEq
      have declared := rawKeyBranch_some_sound base noQuantum environment inputs count
        pair word outputMember
      simpa only [valueEq, leftEq, rightEq] using declared

/-- Every original positive failure target is met eventually in the original prime width. -/
lemma keygen_eventually_ge_target (η : Real) (positive : 0 < η) :
    ∀ᶠ width in Filter.atTop,
      ∀ (populated : Nonempty (Pair width)),
        QuantumAlg.RSA.GeneratorOrder.effectiveCutoffBits ≤ width →
      ∀ (external : Register) (initials : Pair width → OracleInput .empty base external),
        ENNReal.ofReal (1 - η) ≤
          (keygenOutputDistribution base noQuantum environment initials populated
            (NativeFiniteRetry.Calibration.retryCount η)).toOuterMeasure
            Program.KeyAverage.successEvent := by
  have halfPositive : 0 < η / 2 := div_pos positive (by norm_num)
  have eventuallyKey : ∀ᶠ width in Filter.atTop,
      QuantumAlg.RSA.GeneratorOrder.keyFailureBound width < η / 2 :=
    (tendsto_order.1 QuantumAlg.RSA.GeneratorOrder.keyFailureBound_tendsto_zero).2 _ halfPositive
  filter_upwards [eventuallyKey] with width keySmall
  intro populated effective external initials
  exact NativeFiniteRetry.Calibration.realFailureCalibration_twoHalvesSuccess
    η positive _ _ _ (ENNReal.ofReal_le_ofReal keySmall.le)
    (NativeFiniteRetry.Calibration.retryBatchFailure_le_halfTarget effective η positive)
    (keygen_success_ge_rounds base noQuantum environment initials populated effective
      (NativeFiniteRetry.Calibration.retryCount η))

end

end QuantumAlg.Factoring.RSA.Measured.Runtime.GenericKey
