/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Calibration
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Endpoint.Run
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Recovery.Native.Selection.Values

/-! # The actual paid count suffices for the checked recovery map -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

universe u

variable {G : Type u} [Group G]

private abbrev calibratedCount (P : KnownOrderProblem G) : Nat :=
  cappedRetryCount P.order (groupWidth P) (OrderPreparation.width P)

private abbrev calibratedFloor (P : KnownOrderProblem G) : ℝ :=
  (cappedRetryNumerator P.order (groupWidth P) : ℝ) /
    cappedRetryDenominator P.order (groupWidth P) (OrderPreparation.width P)

private lemma calibrated_success_threshold (P : KnownOrderProblem G) (nontrivial : P.order ≠ 1) :
    ENNReal.ofReal ((2 : ℝ) / 3) ≤
      1 - (1 - ENNReal.ofReal (calibratedFloor P)) ^ calibratedCount P := by
  have base : 0 ≤ calibratedFloor P := by
    unfold calibratedFloor
    positivity
  have denominator : (0 : ℝ) <
      cappedRetryDenominator P.order (groupWidth P) (OrderPreparation.width P) := by
    exact_mod_cast cappedRetryDenominator_pos P.order (groupWidth P) (OrderPreparation.width P)
  have numerator : (cappedRetryNumerator P.order (groupWidth P) : ℝ) ≤
      cappedRetryDenominator P.order (groupWidth P) (OrderPreparation.width P) := by
    exact_mod_cast cappedRetryNumerator_le_denominator P
  have subNonneg : 0 ≤ 1 - calibratedFloor P :=
    sub_nonneg.mpr ((div_le_one denominator).2 numerator)
  have fail : (1 - ENNReal.ofReal (calibratedFloor P)) ^ calibratedCount P ≤
      ENNReal.ofReal ((1 : ℝ) / 3) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 base, ← ENNReal.ofReal_pow subNonneg]
    exact ENNReal.ofReal_le_ofReal (cappedRetryCount_failure_le_third P nontrivial)
  have complement : ENNReal.ofReal ((2 : ℝ) / 3) = 1 - ENNReal.ofReal ((1 : ℝ) / 3) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    congr 1
    norm_num
  rw [complement]
  exact tsub_le_tsub_left fail 1

variable [Fintype G]

omit [Fintype G] in
/-- The same selected Fourier family supplies the two-thirds bound at the integer count. -/
lemma calibrated_vector_probability (P : KnownOrderProblem G) (nontrivial : P.order ≠ 1)
    (expansion : OrderExpansion P.order) (secret : Input P) :
    ENNReal.ofReal ((2 : ℝ) / 3) ≤
      (PMF.independentReplicateVector (outcomePMF P expansion)
        (calibratedCount P)).toOuterMeasure
        {outcomes | ∃ index, Probability.SelectedOutcome P secret (outcomes.get index)} := by
  let good := Probability.SelectedOutcome P secret
  have amplified := PMF.independentReplicate_successProbability_ge (outcomePMF P expansion)
    good (calibratedCount P) (ENNReal.ofReal (calibratedFloor P))
    (ENNReal.ofReal ((2 : ℝ) / 3)) (cappedRetryFloor_le_actual P nontrivial expansion secret)
    (calibrated_success_threshold P nontrivial)
  rw [← PMF.independentReplicateVector_toList, PMF.toOuterMeasure_map_apply] at amplified
  have reads :
      List.Vector.toList ⁻¹'
        {samples : List (Canonical.BornBridge.Outcome P) | PMF.ContainsEvent good samples} =
        {outcomes : List.Vector (Canonical.BornBridge.Outcome P) (calibratedCount P) |
          ∃ index, Probability.SelectedOutcome P secret (outcomes.get index)} := by
    ext outcomes
    constructor
    · rintro ⟨sample, member, selected⟩
      obtain ⟨index, same⟩ := (List.Vector.mem_iff_get sample outcomes).mp member
      exact ⟨index, same.symm ▸ selected⟩
    · rintro ⟨index, selected⟩
      exact ⟨outcomes.get index, List.Vector.get_mem index outcomes, selected⟩
  exact amplified.trans_eq (congrArg
    (PMF.independentReplicateVector (outcomePMF P expansion)
      (calibratedCount P)).toOuterMeasure reads)

omit [Fintype G] in
/-- At the paid count the existing checked recovery sends every selected vector to the secret. -/
lemma calibrated_recovery_value (P : KnownOrderProblem G) (nontrivial : P.order ≠ 1)
    (secret : Input P)
    (outcomes : List.Vector (TerminalZMeasure.Outcome (OrderExecution.sampleWidth P))
      (calibratedCount P))
    (selected : ∃ index, Probability.SelectedOutcome P secret (outcomes.get index)) :
    OrderRecovery.Native.recoveryValue P (BinaryEndpoint.recoverySpec P nontrivial)
      (calibratedCount P) (fun index =>
        (OrderEndpoint.rawSamples P (calibratedCount P) outcomes).get index) =
      .optionSome (CShape.wordOfNat (OrderPreparation.width P) secret.secret.val) := by
  exact OrderRecovery.Native.recoveryValue_selected_samples P secret
    (BinaryEndpoint.recoverySpec P nontrivial) rfl (calibratedCount P) outcomes selected

private def calibratedRecoveredOutcome (P : KnownOrderProblem G) (nontrivial : P.order ≠ 1)
    (outcomes : List.Vector (TerminalZMeasure.Outcome (OrderExecution.sampleWidth P))
      (calibratedCount P)) : CShape.Value (.option (.unsignedWord (OrderPreparation.width P))) :=
  OrderRecovery.Native.recoveryValue P (BinaryEndpoint.recoverySpec P nontrivial)
    (calibratedCount P) (fun index => (OrderEndpoint.rawSamples P (calibratedCount P) outcomes).get
      index)

omit [Fintype G] in
/-- The paid count and original checked map give the target on the corresponding Born law. -/
lemma calibrated_recovered_probability (P : KnownOrderProblem G) (nontrivial : P.order ≠ 1)
    (expansion : OrderExpansion P.order) (secret : Input P) :
    ENNReal.ofReal ((2 : ℝ) / 3) ≤
      ((PMF.independentReplicateVector (outcomePMF P expansion)
        (calibratedCount P)).map (calibratedRecoveredOutcome P nontrivial))
        (.optionSome (CShape.wordOfNat (OrderPreparation.width P) secret.secret.val)) := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  refine (calibrated_vector_probability P nontrivial expansion secret).trans
    (MeasureTheory.measure_mono ?_)
  intro observations selected
  exact calibrated_recovery_value P nontrivial secret observations selected

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
