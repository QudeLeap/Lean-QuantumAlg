/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Even.Attempt
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round.Resources
import all QuantumAlg.Core.Base.Accounting.ClassicalWeight
import all QuantumAlg.Core.Base.Depth.WeightedCost

/-! # Every actual fixed even attempt respects the original linear native allowance -/

namespace QuantumAlg.Factoring.ShorStyle.Rational

open Canonical Canonical.DeclaredSource.Runtime Execution ClassicalRoutines ClassicalWorkspace

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat}

local notation "ClassicalCount" =>
  ResourcePool.weightedCount Resource.Event.classicalOperationWeight

private def evenRecoveryBudget (width : Nat) : ResourcePool (CapacityQuery.model width) :=
  CapacityRecovery.charge (.wordBinary .bitXor (width + 1)) +
    (ConstantWord.envelope (CapacityQuery.model width) (width + 1) +
      CapacityRecovery.evenBudget width)

/-- The fixed checked-even program charges only its constant loads, verification and feedback. -/
def evenAttemptBudget (width : Nat) : ResourcePool (CapacityQuery.model width) :=
  evenRecoveryBudget width + CapacityRound.feedbackBudget width

private lemma evenRecover_pool_le (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (parameter : CInputRef ctx (ParameterShape width)) (phase : CInputRef ctx (.bits (2 * width)))
    (output : CWriteRef ctx (.option (.unsignedWord width)))
    (path : (evenRecover modulus parameter phase output).Path) :
    (evenRecover modulus parameter phase output).resourcePool path ≤ evenRecoveryBudget width := by
  apply withCellsFrom_pool_le (model := CapacityQuery.model width) (Transport.id ctx)
    (CapacityRound.fields width) (evenRecoveryBody modulus parameter phase output)
  intro inner cells _ transport _ selected
  let placed := CapacityRound.refs cells transport modulus parameter phase output
  exact CapacityRecovery.seq_le (CapacityRecovery.instruction_le
    (CapacityRecovery.clearWord placed.zero))
    (CapacityRecovery.seq_le (ConstantWord.constantWord_pool_le placed.one 1)
      (CapacityRecovery.even_pool_le placed)) selected

private lemma paidEven_pool_le (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : CapacityRound.FeedbackRefs ctx width) (path : (paidEven modulus refs).Path) :
    (paidEven modulus refs).resourcePool path ≤ evenAttemptBudget width := by
  let sampled := CapacityLoop.parameterized ctx width
  let input := CapacityLoop.liftSampleRead modulus width
  let feedback := CapacityLoop.feedbackAtSample refs
  let parameter := CapacityLoop.parameterCell ctx width
  let liftedModulus := CapacityObservation.liftInput sampled width input
  let liftedParameter := CapacityObservation.liftInput sampled width
    (.storage parameter.toCStorageRef)
  let phase := CInputRef.storage (CapacityObservation.phaseRef sampled width).toCStorageRef
  let result := CapacityObservation.liftWrite sampled width feedback.result
  let check := evenRecover liftedModulus liftedParameter phase result
  let accepted := CapacityRound.feedback feedback
  change ResourcePool.ofList ((CapacityObservation.allocate sampled width).eventTrace path.1 ++
    (check.eventTrace path.2.1 ++ accepted.eventTrace path.2.2)) ≤ _
  rw [CapacityRound.allocation_trace, List.nil_append, ResourcePool.ofList_append]
  exact add_le_add (evenRecover_pool_le liftedModulus liftedParameter phase result path.2.1)
    (CapacityRound.feedback_pool_le feedback path.2.2)

/-- Every syntactic path of the even child pays the same independent native allowance. -/
lemma evenAttempt_pool_le (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : CapacityRound.FeedbackRefs ctx width) (path : (evenAttempt modulus refs).Path) :
    (evenAttempt modulus refs).resourcePool path ≤ evenAttemptBudget width := by
  change (paidEven modulus refs).resourcePool path.2.2 ≤ _
  exact paidEven_pool_le modulus refs path.2.2

/-- Constant loads, verification and feedback use only classical operations. -/
lemma evenAttempt_weighted (width : Nat)
    (weight : Resource.Event (CapacityQuery.model width) → Nat)
    (paid : ∀ operation, weight (.classicalOperation operation) = 1) :
    ResourcePool.weightedCount weight (evenAttemptBudget width) = 4 * width + 15 := by
  have load : ResourcePool.weightedCount weight
      (ConstantWord.envelope (CapacityQuery.model width) (width + 1)) = 2 * (width + 1) := by
    simp [ConstantWord.envelope, ConstantWord.bitEnvelope, ConstantWord.shiftEvent,
      ConstantWord.incrementEvent, ResourcePool.scale, paid]
    omega
  have check : ResourcePool.weightedCount weight
      (CapacityRecovery.verificationBudget (model := CapacityQuery.model width) width) = 7 := by
    simp [CapacityRecovery.verificationBudget, CapacityRecovery.packVerifiedBudget,
      CapacityRecovery.packBudget, CapacityRecovery.charge, PaidVerification.eventBudget,
      NumberTheory.FactorRange.eventBudget, NumberTheory.FactorRange.events,
      NumberTheory.NatModCheck.eventEnvelope, paid]
  simp only [evenAttemptBudget, evenRecoveryBudget, CapacityRecovery.evenBudget,
    ResourcePool.weightedCount_add, load, check]
  simp [CapacityRecovery.charge, CapacityRound.feedbackBudget, FirstAccepted.Direct.copyTrace, paid]
  omega

private lemma evenAttempt_count (width : Nat) :
    ClassicalCount (evenAttemptBudget width) = 4 * width + 15 :=
  evenAttempt_weighted width Resource.Event.classicalOperationWeight fun _ => rfl

/-- The old linear classical bound holds on every path of the paid even child. -/
lemma evenAttempt_classical_le (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : CapacityRound.FeedbackRefs ctx width) (path : (evenAttempt modulus refs).Path) :
    ClassicalCount ((evenAttempt modulus refs).resourcePool path) ≤ 46 * width + 172 :=
  (ResourcePool.weightedCount_mono Resource.Event.classicalOperationWeight
    (evenAttempt_pool_le modulus refs path)).trans
      ((evenAttempt_count width).le.trans (by omega))

end

end QuantumAlg.Factoring.ShorStyle.Rational
