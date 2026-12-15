/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Program.Probability.Retry
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Program.Kernel.Formula
import all QuantumAlg.Util.PMF.FiniteWeights

/-!
# The original first-success probability law at all natural retry counts
-/

namespace QuantumAlg.Factoring.RSA.Measured.Program.Probability

noncomputable section

open Execution ClassicalRoutines EkeraHastadStyle.Canonical
open scoped BigOperators

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable [configuration : Configuration]

/-- Original chronological first-success distribution at every natural retry count. -/
def outputDistribution {N : Nat} (input : Input N) (count : Nat) : PMF (Factor N) :=
  FirstAccepted.Direct.Optional.Distribution.selectedDistribution (batchDistribution input) count

variable (base : RuntimeCtx .quantum) (N : Nat)

/-- Arbitrary final factor weights of the actual positive parent kernel have the original law. -/
lemma rsaMeasuredProbability_positiveKernel_output (input : Input N) (laterCount : Nat)
    (weight : Factor N → ℂ) (original : Store base) :
    positiveParentReferenceKernel base N laterCount
        (fun stored => weight (selectedRead base N (laterCount + 1) stored)) original =
      ∑ output : Factor N,
        ((outputDistribution input (laterCount + 1) output).toReal : ℂ) * weight output := by
  let remaining : Factor N → ℂ := fun first =>
    ∑ values : List.Vector (Factor N) laterCount,
      ((PMF.independentReplicateVector (batchDistribution input) laterCount values).toReal : ℂ) *
        weight (FirstAccepted.Direct.Optional.Distribution.firstValue (first :: values.toList))
  have tail : laterBatchesParentReferenceKernel base N laterCount
      (fun stored => weight (selectedRead base N (laterCount + 1)
        (parentSelectionStore base N (laterCount + 1) stored))) =
      (fun stored => remaining (factorRead base N (laterCount + 1) stored 0)) := by
    funext stored
    exact rsaMeasuredProbability_laterBatches_selected base N input laterCount weight stored
  have firstMoment : positiveParentReferenceKernel base N laterCount
      (fun stored => weight (selectedRead base N (laterCount + 1) stored)) original =
      ∑ factor : Factor N, ((batchDistribution input factor).toReal : ℂ) * remaining factor := by
    rw [rsaMeasuredProbability_batchDistribution_weighted]
    unfold positiveParentReferenceKernel sourceParentReferenceKernel tailParentReferenceKernel
    rw [tail]
    apply Finset.sum_congr rfl
    intro sample _
    apply congrArg (fun value : ℂ => (((2 ^ residueSamplingBits N : Nat) : ℝ)⁻¹ : ℂ) * value)
    have actual := rsaMeasuredProbability_batchBody_factorKernel base N (laterCount + 1) input
      sample 0 (fun factors => remaining (factors 0))
      (sourceStore N (Recycling.ClassicalFrame.sampleRef base N (laterCount + 1) 0)
        (Recycling.ClassicalFrame.parameterRef base N (laterCount + 1) 0)
        (Recycling.ClassicalFrame.pushStore base N (laterCount + 1) original) sample)
      (rsaMeasuredParent_sourceStore_parameter N _ _ input _ sample)
      (rsaMeasuredProbability_sourceStore_sample base N (laterCount + 1) input 0 _ sample)
    simpa only [Function.update_self] using actual
  refine firstMoment.trans ?_
  have mapped := PMF.sum_map_toReal_mul
    (PMF.independentReplicateVector (batchDistribution input) (laterCount + 1))
    (fun values => FirstAccepted.Direct.Optional.Distribution.firstValue values.toList) weight
  have vector := PMF.independentReplicateVector_weighted_cons (batchDistribution input)
    laterCount (fun values => weight
      (FirstAccepted.Direct.Optional.Distribution.firstValue values.toList))
  exact (mapped.trans (by simpa only [List.Vector.toList_cons] using vector)).symm

/-- No attempted batch leaves the original selected factor empty. -/
lemma outputDistribution_zero (input : Input N) :
    outputDistribution input 0 = PMF.pure .optionNone := by
  simp only [outputDistribution, FirstAccepted.Direct.Optional.Distribution.selectedDistribution,
    PMF.independentReplicateVector, PMF.pure_map,
    FirstAccepted.Direct.Optional.Distribution.firstValue, List.Vector.toList_nil, List.foldl_nil]

end

end QuantumAlg.Factoring.RSA.Measured.Program.Probability
