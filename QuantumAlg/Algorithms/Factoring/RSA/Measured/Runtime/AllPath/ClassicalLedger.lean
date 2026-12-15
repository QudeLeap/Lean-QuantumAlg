/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Events
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Member
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Opening
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Inverse
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Shared.EventLedger
import all QuantumAlg.Components.Classical.NumberTheory.XGCD.Native.RawEngine.EventLedger
import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.EventLedger
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Recovery.Shared
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Lll.Prefix
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Lll.Tail
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Scan.Tail
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Scan.Pool
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.QuadraticPool

/-! # The exact independent paid ledger contains only classical events -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open Execution
open EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

noncomputable section

attribute [local simp] ResourcePool.resourcePool_count_ofCounts ResourcePool.ofList_cons
  ResourcePool.ofList_nil ResourcePool.ofList_append ResourcePool.count_singleton

private lemma count_ite_gate (guard : Prop) [Decidable guard] (gate : AlgorithmGate.Coordinate)
    (onTrue onFalse : ResourcePool Model) :
    ResourcePool.count (.gate gate : Resource.Event Model) (if guard then onTrue else onFalse) =
      if guard then ResourcePool.count (.gate gate : Resource.Event Model) onTrue else
        ResourcePool.count (.gate gate : Resource.Event Model) onFalse := by
  split
  · rfl
  · rfl

attribute [local simp] count_ite_gate

private lemma draw_gate_zero (q w : Nat) (gate : AlgorithmGate.Coordinate) :
    ResourcePool.count (.gate gate : Resource.Event Model) (literalDrawEnvelope q w) = 0 := by
  simp [literalDrawEnvelope, literalSourceProposal, literalSourceDecision,
    literalDecisionInitialization, literalGcd, literalDecisionResult, literalDecisionAccepted,
    literalClassicalEvent]

private lemma setup_gate_zero (q w : Nat) (gate : AlgorithmGate.Coordinate) :
    ResourcePool.count (.gate gate : Resource.Event Model) (literalSetupEnvelope q w) = 0 := by
  simp [literalSetupEnvelope, literalRuntimePower, literalMultiply, literalClassicalEvent]

private lemma prepare_gate_zero (w : Nat) (gate : AlgorithmGate.Coordinate) :
    ResourcePool.count (.gate gate : Resource.Event Model) (literalPreparationClassical w) = 0 := by
  simp [literalPreparationClassical, literalClassicalEvent]

private lemma select_gate_zero (q count : Nat) (gate : AlgorithmGate.Coordinate) :
    ResourcePool.count (.gate gate : Resource.Event Model)
      (literalSelectionClassical q count) = 0 := by
  simp [literalSelectionClassical, literalClassicalEvent]

open ClassicalRoutines.NumberTheory

private lemma inverse_gate_zero (w : Nat) (gate : AlgorithmGate.Coordinate) :
    ResourcePool.count (.gate gate : Resource.Event Model) (literalCheckedInverse w) = 0 := by
  simp [literalCheckedInverse, Checked.Native.Shared.sharedCheckedInverseLedger,
    Checked.Native.Shared.sharedCheckedOpening, Checked.Native.Shared.sharedCheckedResize,
    Checked.Native.Shared.sharedCheckedRaw, Checked.Native.Shared.sharedCheckedDecision,
    XGCD.Native.initializationLedger, XGCD.Native.activeLedger, XGCD.Native.outputLedger,
    XGCD.Native.nativeEvent, Checked.SignedReduction.Native.signedReductionLedger]

private lemma member_gate_zero (m ell w : Nat) (gate : AlgorithmGate.Coordinate) :
    ResourcePool.count (.gate gate : Resource.Event Model)
      (literalMemberClassical m ell w) = 0 := by
  simp [literalMemberClassical, literalSuffix, literalPrepared, literalRow, literalNegativePrefix,
    literalInversePreparation, literalClassicalEvent, literalMultiply,
    inverse_gate_zero, prepare_gate_zero]

private lemma recoveryPower_gate_zero (w count : Nat) (gate : AlgorithmGate.Coordinate) :
    ResourcePool.count (.gate gate : Resource.Event Model) (literalPower .empty w count) = 0 := by
  simp [literalPower]

private lemma recoverySlot_gate_zero (w q : Nat) (gate : AlgorithmGate.Coordinate) :
    ResourcePool.count (.gate gate : Resource.Event Model) (literalFixedSlot .empty w q) = 0 := by
  simp [literalFixedSlot, fixedPrefixEvents, literalScaleEvents, literalMergedExponent,
    exponentSign, exponentMagnitude, exponentTail, literalCandidateSelection,
    recoveryPower_gate_zero]

private lemma recoveryTarget_gate_zero (m ell w : Nat) (gate : AlgorithmGate.Coordinate) :
    ResourcePool.count (.gate gate : Resource.Event Model)
      (literalSavedTarget .empty m ell w) = 0 := by
  simp [literalSavedTarget, literalDecode, literalBasis, literalPowerWord, literalWideTarget,
    literalScalePreimage, literalCenteredCoordinate, literalInitialized, literalNearestTail,
    literalSignedAlphabet]

private lemma recoveryQuadratic_gate_zero (w : Nat) (gate : AlgorithmGate.Coordinate) :
    ResourcePool.count (.gate gate : Resource.Event Model)
      (literalGuardedRecovery .empty w) = 0 := by
  simp [literalGuardedRecovery, literalQuadraticCandidate, literalQuadraticCheck,
    literalNatSub, literalNatSqrt]

private lemma recovery_gate_zero (q m ell w source members : Nat)
    (gate : AlgorithmGate.Coordinate) :
    ResourcePool.count (.gate gate : Resource.Event Model)
      (literalRecoveryPoolFor .empty q m ell w source members) = 0 := by
  simp [literalRecoveryPoolFor, literalRecoverySetup, literalRecoveryInit, literalEarlyFactor,
    -ResourcePool.scale_succ,
    literalRecoveryOutput, literalPairReset, literalLoadConstants, literalRecoveryScan,
    recoveryPower_gate_zero, recoverySlot_gate_zero, recoveryTarget_gate_zero,
    recoveryQuadratic_gate_zero]

/-- The independent paid-classical ledger contains no native gate coordinate. -/
lemma literal_paid_gate_count (N members count : Nat) (gate : AlgorithmGate.Coordinate) :
    ResourcePool.count (.gate gate : Resource.Event Model) (literalRunClassical N members count) =
      0 := by
  simp [literalRunClassical, draw_gate_zero, setup_gate_zero, prepare_gate_zero,
    select_gate_zero, member_gate_zero, recovery_gate_zero]

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
