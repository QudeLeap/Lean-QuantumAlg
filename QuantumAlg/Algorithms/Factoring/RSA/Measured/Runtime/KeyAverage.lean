/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.FixedFour
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Program.KeyAverage.Facts

/-!
# Ordered-key success of the runtime-modulus four-batch RSA program

The original 1024-bit ordered prime pair is sampled once. Its branch reads
its modulus from the supplied runtime input and executes all four batches on
that key. The good-key estimate uses the actual supported factor and
conditional success laws of that same branch.
-/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

noncomputable section

open Execution EkeraHastadStyle.Canonical

attribute [local instance] Configuration.rsa2048

private abbrev Pair := QuantumAlg.RSA.RSAKeyPairBits 1024

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (modulus : (pair : Pair) → CInputRef base (.unsignedWord (arithmeticBits pair.modulus + 1)))
  (environment : Model.Environment) {Reference : Register}
  (inputs : Pair → OracleInput Model.classicalOracles base Reference)

private def rawKeyBranch (pair : Pair) :
    PMF (LatticeBatchRecoveryOutput.OutputShape pair.modulus).Value :=
  (run base noQuantum pair.modulus (modulus pair) (inputOfKeyPair pair) 4).outputDistribution
    environment (inputs pair)

private def keyBranch (pair : Pair) : PMF (Nat × Nat × Option Nat) :=
  (rawKeyBranch base noQuantum modulus environment inputs pair).map fun value =>
    (pair.p, pair.q, NativeRetrySelection.decodeFactor value)

/-- The original ordered-key PMF binds the actual runtime branch exactly once. -/
def keygenOutputDistribution (populated : Nonempty Pair) :
    PMF (Nat × Nat × Option Nat) :=
  (QuantumAlg.RSA.RSAKeyGenBits 1024 populated).bind
    (keyBranch base noQuantum modulus environment inputs)

private def exceptional (pair : Pair) : Prop :=
  2 ^ QuantumAlg.RSA.GeneratorOrder.gcdLossBits 1024 ≤ Nat.gcd (pair.p - 1) (pair.q - 1)

private lemma effective_width : QuantumAlg.RSA.GeneratorOrder.effectiveCutoffBits ≤ 1024 := by
  norm_num [QuantumAlg.RSA.GeneratorOrder.effectiveCutoffBits]

private lemma decoded_success_of_supported_factors (N p q : Nat)
    (actual : PMF (LatticeBatchRecoveryOutput.OutputShape N).Value)
    (factors : ∀ word : CShape.Word (modulusBits N),
      CShape.Value.optionSome word ∈ actual.support → word.toNat = p ∨ word.toNat = q) :
    (actual.map (fun value => (p, q, NativeRetrySelection.decodeFactor value))).toOuterMeasure
        Program.KeyAverage.successEvent =
      actual.toOuterMeasure {value | value ≠ CShape.Value.optionNone} := by
  rw [PMF.toOuterMeasure_map_apply]
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext value
  simp only [Set.mem_inter_iff]
  apply and_congr_left
  intro supported
  cases value with
  | optionNone =>
      change (∃ factor, (none : Option Nat) = some factor ∧
        (factor = p ∨ factor = q)) ↔
        (CShape.Value.optionNone : (LatticeBatchRecoveryOutput.OutputShape N).Value) ≠
          .optionNone
      simp only [reduceCtorEq, false_and, exists_false, ne_eq, not_true_eq_false]
  | optionSome word =>
      have factor := factors word supported
      change (∃ factor, some word.toNat = some factor ∧ (factor = p ∨ factor = q)) ↔ _
      constructor
      · intro _ impossible
        cases impossible
      · intro _
        exact ⟨word.toNat, rfl, factor⟩

private def goodKeyOfPair (pair : Pair) (good : ¬ exceptional pair) :
    GoodKeyModel pair.modulus :=
  ⟨1024, pair, rfl, effective_width, Nat.lt_of_not_ge good⟩

private lemma supported_key_output (pair : Pair) (good : ¬ exceptional pair)
    (admitted : ∀ entry, 0 < ((inputs pair).state.block entry).mass →
      (entry.1.read (modulus pair)).toNat = pair.modulus) :
    (keyBranch base noQuantum modulus environment inputs pair).toOuterMeasure
      Program.KeyAverage.successEvent =
    (rawKeyBranch base noQuantum modulus environment inputs pair).toOuterMeasure
      {value | value ≠ CShape.Value.optionNone} := by
  let actual := rawKeyBranch base noQuantum modulus environment inputs pair
  let key := goodKeyOfPair pair good
  exact decoded_success_of_supported_factors pair.modulus pair.p pair.q actual
    (fun word positive => fixedFour_some_factor base noQuantum pair.modulus (modulus pair)
      key environment (inputs pair) admitted word positive)

private def fixedKeyOfPair (pair : Pair) (good : ¬ exceptional pair) :
    NativeRSA2048.FixedKeyModel pair.modulus :=
  ⟨goodKeyOfPair pair good, rfl⟩

private lemma rawKeyBranch_fixed (pair : Pair) (good : ¬ exceptional pair) :
    rawKeyBranch base noQuantum modulus environment inputs pair =
      (run base noQuantum pair.modulus (modulus pair) (fixedKeyOfPair pair good).val.input
        4).outputDistribution environment (inputs pair) := rfl

private lemma raw_key_success (pair : Pair) (good : ¬ exceptional pair)
    (admitted : ∀ entry, 0 < ((inputs pair).state.block entry).mass →
      (entry.1.read (modulus pair)).toNat = pair.modulus) :
    1 - NativeRSA2048.Calibration.twentyBatchFailure ^ 4 ≤
      (rawKeyBranch base noQuantum modulus environment inputs pair).toOuterMeasure
        {value | value ≠ CShape.Value.optionNone} := by
  rw [rawKeyBranch_fixed base noQuantum modulus environment inputs pair good]
  exact fixedFour_success base noQuantum pair.modulus (modulus pair) environment
    (Reference := Reference) (inputs pair) admitted (fixedKeyOfPair pair good)

private lemma good_branch_success (pair : Pair) (good : ¬ exceptional pair)
    (admitted : ∀ entry, 0 < ((inputs pair).state.block entry).mass →
      (entry.1.read (modulus pair)).toNat = pair.modulus) :
    1 - NativeRSA2048.Calibration.twentyBatchFailure ^ 4 ≤
      (keyBranch base noQuantum modulus environment inputs pair).toOuterMeasure
        Program.KeyAverage.successEvent := by
  rw [supported_key_output base noQuantum modulus environment inputs pair good admitted]
  exact raw_key_success base noQuantum modulus environment inputs pair good admitted

/-- The actual ordered-key law achieves the original RSA-2048 success target. -/
lemma keygen_success_ge_99 (populated : Nonempty Pair)
    (admitted : ∀ pair entry, 0 < ((inputs pair).state.block entry).mass →
      (entry.1.read (modulus pair)).toNat = pair.modulus) :
    ENNReal.ofReal ((99 : Real) / 100) ≤
      (keygenOutputDistribution base noQuantum modulus environment inputs
        populated).toOuterMeasure Program.KeyAverage.successEvent := by
  let distribution := QuantumAlg.RSA.RSAKeyGenBits 1024 populated
  let failure := NativeRSA2048.Calibration.twentyBatchFailure ^ 4
  have goodMass :
      1 - ENNReal.ofReal (QuantumAlg.RSA.GeneratorOrder.keyFailureBound 1024) ≤
        distribution.toOuterMeasure {pair | ¬ exceptional pair} :=
    Program.KeyAverage.rsaMeasuredKeyAverage_goodKeyMass_ge 1024 populated effective_width
  have branches := PMF.bind_eventProbability_ge_goodMass_mul distribution
    (keyBranch base noQuantum modulus environment inputs) exceptional
    (fun output => output ∈ Program.KeyAverage.successEvent) (1 - failure)
    (fun pair good => good_branch_success base noQuantum modulus environment inputs pair good
      (admitted pair))
  exact NativeRSA2048.Calibration.combinedSuccess_twentyByFour_ge_99.trans
    (Program.KeyAverage.rsaMeasuredKeyAverage_successFloor_of_goodMass_lower
      (ENNReal.ofReal (QuantumAlg.RSA.GeneratorOrder.keyFailureBound 1024)) failure
      _ _ goodMass branches)

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
