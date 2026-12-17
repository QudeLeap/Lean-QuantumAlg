/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.OutputLaw
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Success.Count
import all
QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Selection.Values
import all
QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Finite.Calibration

/-! # Conditional success and checked factors of the actual stored-modulus RSA execution -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

noncomputable section

open Execution ClassicalRoutines.FirstAccepted.Direct EkeraHastadStyle.Canonical

attribute [local instance] Classical.decEq

variable {batchExtra : Nat} [configuration : Configuration batchExtra]

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) {N : Nat}
  (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
  (specification : Input N) (count : Nat) (environment : Model.Environment)
  {Reference : Register} (initial : OracleInput Model.classicalOracles base Reference)
  (admitted : ∀ entry, 0 < (initial.state.block entry).mass → (entry.1.read modulus).toNat = N)

include admitted in
/-- The actual output is empty precisely at the original finite-retry failure probability. -/
lemma run_none :
    (run base noQuantum N modulus specification count).outputDistribution environment initial
        CShape.Value.optionNone =
      sampledBatchOutputPMFAtCount specification membersPerBatch none ^ count := by
  rw [run_outputDistribution base noQuantum N modulus specification count environment initial
    admitted, Program.Probability.outputDistribution,
    Optional.Distribution.selectedDistribution_none]
  exact congrArg (fun probability : ENNReal => probability ^ count)
    (NativeRetrySelection.batch_outputValue_none_atCount specification)

include admitted in
/-- Populated actual output has the exact complementary success probability, including zero. -/
lemma run_successProbability :
    ((run base noQuantum N modulus specification count).outputDistribution environment
      initial).toOuterMeasure {value | value ≠ CShape.Value.optionNone} =
        1 - sampledBatchOutputPMFAtCount specification membersPerBatch none ^ count := by
  rw [PMF.eventProbability_eq_one_sub_complement]
  have complement : {value : (LatticeBatchRecoveryOutput.OutputShape N).Value |
      ¬ value ≠ CShape.Value.optionNone} = {CShape.Value.optionNone} := by
    ext value
    simp only [not_not, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  rw [complement, PMF.toOuterMeasure_apply_singleton,
    run_none base noQuantum modulus specification count environment initial admitted]

include admitted in
/-- Every supported populated actual result is a checked nontrivial factor. -/
lemma run_some_sound (word : CShape.Word (modulusBits N))
    (supported : CShape.Value.optionSome word ∈
      ((run base noQuantum N modulus specification count).outputDistribution
        environment initial).support) :
    word.toNat ∣ N ∧ 1 < word.toNat ∧ word.toNat < N := by
  rw [run_outputDistribution base noQuantum N modulus specification count environment initial
    admitted, Program.Probability.outputDistribution] at supported
  exact NativeRetrySelection.batch_outputValue_some_sound_atCount specification word
    (Optional.Distribution.selectedDistribution_some_support _ count word supported)

include admitted in
/-- The original conditional floor applies to the same actual stored-modulus execution. -/
lemma run_successProbability_ge (key : GoodKeyModel N) :
    1 - NativeFiniteRetry.Calibration.batchFailure key.bitWidth ^ count ≤
      ((run base noQuantum N modulus specification count).outputDistribution environment
        initial).toOuterMeasure {value | value ≠ CShape.Value.optionNone} := by
  rw [run_successProbability base noQuantum modulus specification count environment initial
    admitted]
  have sameFailure := congrArg
    (fun proof : Input N => sampledBatchOutputPMFAtCount proof membersPerBatch none)
    (Subsingleton.elim specification key.input)
  rw [sameFailure]
  exact tsub_le_tsub_left
    (pow_le_pow_left (NativeBatchSuccess.sampled_none_le_of_count_ge key
      (by have original : 14 ≤ Configuration.additionalMembers := configuration.originalMembers
          unfold membersPerBatch
          omega)) count) 1

include admitted in
/-- Exact real calibration for the original positive-target execution. -/
lemma run_successProbability_ge_halfTarget (key : GoodKeyModel N) (η : Real) (positive : 0 < η) :
    1 - ENNReal.ofReal (η / 2) ≤
      ((run base noQuantum N modulus specification
        (NativeFiniteRetry.Calibration.retryCount η)).outputDistribution environment
          initial).toOuterMeasure {value | value ≠ CShape.Value.optionNone} :=
  (tsub_le_tsub_left
    (NativeFiniteRetry.Calibration.retryBatchFailure_le_halfTarget key.effective η positive)
    1).trans (run_successProbability_ge base noQuantum modulus specification
      _ environment initial admitted key)

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
