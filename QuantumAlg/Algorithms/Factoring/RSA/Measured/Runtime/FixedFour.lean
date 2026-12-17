/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.OutputLaw
import all QuantumAlg.Algorithms.Factoring.RSA2048.Measured.Calibration
import all
QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Selection.Values

/-!
# Four actual batches for a fixed good RSA key

The finite-retry bound and supported factor theorem apply to the same
runtime-modulus execution and its original precision and member count.
-/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

noncomputable section

open Execution ClassicalRoutines EkeraHastadStyle.Canonical

attribute [local instance] Configuration.rsa2048

/-- The member iterator in this specialization executes twenty members in every batch. -/
lemma fixedFour_member_count : membersPerBatch = 20 := rfl

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
  (key : GoodKeyModel N) (environment : Model.Environment) {Reference : Register}
  (initial : OracleInput Model.classicalOracles base Reference)
  (admitted : ∀ entry, 0 < (initial.state.block entry).mass → (entry.1.read modulus).toNat = N)

private lemma ninetyNine_of_fixedLower {probability : ENNReal}
    (lower : 1 - NativeRSA2048.Calibration.twentyBatchFailure ^ 4 ≤ probability) :
    ENNReal.ofReal ((99 : Real) / 100) ≤ probability := by
  have floor : ENNReal.ofReal ((99 : Real) / 100) ≤
      1 - NativeRSA2048.Calibration.twentyBatchFailure ^ 4 :=
    NativeRSA2048.Calibration.combinedSuccess_twentyByFour_ge_99.trans
      (tsub_le_tsub_left (le_add_of_nonneg_left zero_le) 1)
  exact floor.trans lower

include admitted in
/-- Four actual twenty-member batches achieve the sharp conditional RSA-2048 floor. -/
lemma fixedFour_success (model : NativeRSA2048.FixedKeyModel N) :
    1 - NativeRSA2048.Calibration.twentyBatchFailure ^ 4 ≤
      PMF.toOuterMeasure
        ((run base noQuantum N modulus model.val.input 4).outputDistribution environment initial)
        {value | value ≠ CShape.Value.optionNone} := by
  rw [run_outputDistribution base noQuantum N modulus model.val.input 4 environment initial
    admitted, PMF.eventProbability_eq_one_sub_complement]
  have complement : {value : (LatticeBatchRecoveryOutput.OutputShape N).Value |
      ¬ value ≠ CShape.Value.optionNone} = {CShape.Value.optionNone} := by
    ext value
    simp only [not_not, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  rw [complement, PMF.toOuterMeasure_apply_singleton, Program.Probability.outputDistribution,
    ClassicalRoutines.FirstAccepted.Direct.Optional.Distribution.selectedDistribution_none]
  change _ ≤ 1 - ((sampledBatchOutputPMFAtCount model.val.input membersPerBatch).map
    LatticeBatchRecoveryOutput.outputValue CShape.Value.optionNone) ^ 4
  rw [NativeRetrySelection.batch_outputValue_none_atCount]
  exact tsub_le_tsub_left
    (pow_le_pow_left (RSA2048.Measured.rsaMeasured2048_batchFailure_twenty_le model) 4) 1

include admitted in
/-- The same four-batch physical output has the original conditional .99 floor. -/
lemma fixedFour_success_ge_99 (model : NativeRSA2048.FixedKeyModel N) :
    ENNReal.ofReal ((99 : Real) / 100) ≤
      PMF.toOuterMeasure
        ((run base noQuantum N modulus model.val.input 4).outputDistribution environment initial)
        {value | value ≠ CShape.Value.optionNone} := by
  apply ninetyNine_of_fixedLower
  exact fixedFour_success base noQuantum N modulus environment initial admitted model

include admitted in
/-- Every supported populated result is one of the same chosen ordered pair's factors. -/
lemma fixedFour_some_factor (word : CShape.Word (modulusBits N))
    (supported : CShape.Value.optionSome word ∈
      ((run base noQuantum N modulus key.input 4).outputDistribution environment initial).support) :
    word.toNat = key.pair.p ∨ word.toNat = key.pair.q := by
  rw [run_outputDistribution base noQuantum N modulus key.input 4 environment initial admitted,
    Program.Probability.outputDistribution] at supported
  obtain ⟨divides, greater, smaller⟩ :=
    NativeRetrySelection.batch_outputValue_some_sound_atCount key.input word
      (FirstAccepted.Direct.Optional.Distribution.selectedDistribution_some_support
        _ 4 word supported)
  simpa only [GoodKeyModel.semiprime_leftFactor, GoodKeyModel.semiprime_rightFactor] using
    key.semiprime.nontrivial_factor_eq_declared divides greater smaller

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
