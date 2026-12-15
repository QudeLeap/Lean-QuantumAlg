/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Recovery.Preparation
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Lll.Prefix
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Lll.Tail
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.QuadraticPool
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Selection.Init
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Pair.NearestPlane.SavedTarget.Resources.Budget
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.LLL.Input.Program.Resources.Budget
import all QuantumAlg.Util.RSA.ShortLog.Reduction
import all QuantumAlg.Core.Base.Accounting.ResourcePool
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.PoolMax

/-! # Complete native allowance of the actual borrowed-modulus lattice recovery -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution LatticeFixedBatchRecoveryMachine

noncomputable section

variable (oracles : OracleModel)

private def literalRecoverySetup (q source : Nat) : ResourcePool (recoveryLiteralModel oracles) :=
  ResourcePool.ofList (model := recoveryLiteralModel oracles)
    [.classicalOperation (.residueEncoding .pack q),
      .classicalOperation (.wordResize source (q + 1)),
      .classicalOperation (.wordResize (q + 1) q),
      .classicalOperation (.wordUnary .decrement q),
      .classicalOperation (.wordUnary .shiftRight q)] +
    literalPower oracles q q

private def literalRecoveryInit (q wide : Nat) : ResourcePool (recoveryLiteralModel oracles) :=
  let center := wide + 1
  let factor := center + 1
  ResourcePool.ofList (model := recoveryLiteralModel oracles)
    [.classicalOperation (.wordResize (q + 1) (center + center)),
      .classicalOperation (.wordBinary .bitXor factor),
      .classicalOperation (.wordUnary .increment factor),
      .classicalOperation (.wordBinary .bitXor factor)]

private def literalEarlyFactor (q factor : Nat) : ResourcePool (recoveryLiteralModel oracles) :=
  let execution := recoveryLiteralModel oracles
  ResourcePool.singleton (model := execution) (.classicalOperation (.wordResize q factor)) +
    (ResourcePool.ofList (model := execution)
      [.classicalOperation (.bit .not), .classicalOperation (.bit .and)] +
      ResourcePool.ofList (model := execution)
        [.classicalOperation (.wordUnary .copy factor), .classicalOperation (.bit .copy)])

private def literalRecoveryOutput (q factor : Nat) : ResourcePool (recoveryLiteralModel oracles) :=
  ResourcePool.ofList (model := recoveryLiteralModel oracles)
    [.classicalOperation (.wordResize factor q),
      .classicalOperation (.nominalEncoding (.packOption q))]

private def literalPairReset (measured wide : Nat) : ResourcePool (recoveryLiteralModel oracles) :=
  let execution := recoveryLiteralModel oracles
  ResourcePool.scale 2 (ResourcePool.singleton (model := execution)
    (.classicalOperation (.wordBinary .bitXor measured))) +
  ResourcePool.scale 11 (ResourcePool.singleton (model := execution)
    (.classicalOperation (.wordBinary .bitXor wide)))

private def literalLoadConstants (m wide : Nat) : ResourcePool (recoveryLiteralModel oracles) :=
  let execution := recoveryLiteralModel oracles
  ResourcePool.ofList (model := execution)
    [.classicalOperation (.wordBinary .bitXor wide),
      .classicalOperation (.wordBinary .bitXor wide),
      .classicalOperation (.wordUnary .increment wide)] +
    ResourcePool.scale m (ResourcePool.singleton (model := execution)
      (.classicalOperation (.wordUnary .shiftLeft wide)))

private def literalRecoveryScan (q wide : Nat) : ResourcePool (recoveryLiteralModel oracles) :=
  let execution := recoveryLiteralModel oracles
  ResourcePool.singleton (model := execution) (.classicalOperation (.bit .xor)) +
    (ResourcePool.scale 404685 (literalFixedSlot oracles wide q) +
      ResourcePool.scale 11278533
        (ResourcePool.singleton (model := execution)
          (.classicalOperation (.wordUnary .increment wide))) +
      ResourcePool.scale 11278533
        (ResourcePool.singleton (model := execution)
          (.classicalOperation (.wordUnary .decrement wide))))

private def literalInitialized (fuel wide : Nat) : ResourcePool (recoveryLiteralModel oracles) :=
  let execution := recoveryLiteralModel oracles
  (ResourcePool.scale 6 (ResourcePool.ofList (model := execution)
    [.classicalOperation (.wordBinary .mulLow wide),
      .classicalOperation (.wordBinary .mulLow wide),
      .classicalOperation (.wordBinary .add wide),
      .classicalOperation (.wordBinary .mulLow wide),
      .classicalOperation (.wordBinary .add wide)]) +
    ResourcePool.ofList (model := execution)
      [.classicalOperation (.bit .xor), .classicalOperation (.bit .xor)]) +
  ResourcePool.scale (130 * fuel) (literalSignedAlphabet oracles wide)

private def literalNearestTail (wide : Nat) : ResourcePool (recoveryLiteralModel oracles) :=
  ResourcePool.scale 3 (ResourcePool.singleton (model := recoveryLiteralModel oracles)
    (.classicalOperation (.wordUnary .copy wide))) +
    ResourcePool.scale 128 (literalSignedAlphabet oracles wide)

private def literalSavedTarget (m ell wide : Nat) : ResourcePool (recoveryLiteralModel oracles) :=
  let decoded := literalDecode oracles (ell + m) ell
  let decodedTarget := ((decoded + decoded) + literalBasis oracles (ell + m) wide) +
    literalWideTarget oracles m ell wide
  (decodedTarget + literalInitialized oracles (12 * (ell + m) + 10) wide) +
    literalNearestTail oracles wide

private def literalGuardedRecovery (wide : Nat) : ResourcePool (recoveryLiteralModel oracles) :=
  let execution := recoveryLiteralModel oracles
  let center := wide + 1
  let width := center + center
  let reset := ResourcePool.ofList (model := execution)
    [.classicalOperation (.wordBinary .bitXor (width + width)),
      .classicalOperation (.wordBinary .bitXor width),
      .classicalOperation (.wordBinary .bitXor width),
      .classicalOperation (.wordBinary .bitXor width)]
  let check := literalQuadraticCheck oracles wide
  reset + (literalQuadraticCandidate oracles wide + (check + check))

private lemma savedTarget_eq (N : Nat) :
    LatticePairNearestPlaneSavedTarget.eventEnvelope (model := recoveryLiteralModel oracles) N =
      literalSavedTarget oracles (shortLogBits N) (tradeoffBits N)
        (LatticeWideLllMachine.Width N) := by
  unfold LatticePairNearestPlaneSavedTarget.eventEnvelope LatticeWideLllMachine.eventEnvelope
    literalSavedTarget
  rw [decodeTarget_eq_literal, initializedLll_eq_literal, nearestPlaneTail_eq_literal]
  unfold literalInitialized literalNearestTail RSA.shortLogRecoveryFuel
  rfl

/-- The count of unordered pairs is independent and ranges over every actual member pair. -/
def literalRecoveryPoolFor (q m ell wide source additionalMembers : Nat) :
    ResourcePool (recoveryLiteralModel oracles) :=
  let measured := (ell + m) + ell
  let factor := wide + 1 + 1
  let setup := literalRecoverySetup oracles q source
  let shared := setup + literalRecoveryInit oracles q wide
  let prepared := literalSavedTarget oracles m ell wide +
    (literalLoadConstants oracles m wide + setup)
  let pair := literalPairReset oracles measured wide +
    ((prepared + literalRecoveryScan oracles q wide) + literalGuardedRecovery oracles wide)
  shared + ((literalEarlyFactor oracles q factor +
    ResourcePool.scale (Nat.choose (additionalMembers + 2) 2) pair) +
    literalRecoveryOutput oracles q factor)

/-- Retain precisely the native budget historically proved for the actual recovery program. -/
lemma runtimeEventEnvelope_eq_literalFor (N source additionalMembers : Nat) :
    runtimeEventEnvelope (model := recoveryLiteralModel oracles) N source additionalMembers =
      literalRecoveryPoolFor oracles (Nat.clog 2 N) (shortLogBits N) (tradeoffBits N)
        (LatticeWideLllMachine.Width N) source additionalMembers := by
  unfold runtimeEventEnvelope runtimeSharedEnvelope runtimePairsEnvelope runtimePairEnvelope
    runtimePairPrefixEnvelope runtimeScanEnvelope
  rw [runtimeSetupEnvelope_eq_literal, quadraticInitialization_eq_literal, earlyFactor_eq_literal,
    pairReset_eq_literal, savedTarget_eq, loadConstants_eq_literal,
    runtimeOffsetsEnvelope_eq_literal,
    quadraticGuarded_eq_literal, outputEvent_eq_literal]
  unfold literalRecoveryPoolFor literalRecoverySetup literalRecoveryInit literalEarlyFactor
    literalRecoveryOutput literalPairReset literalLoadConstants literalRecoveryScan
    literalGuardedRecovery LatticePairRecoveryFold.PairCount
    LatticeCandidateSelectorInit.clearAcceptedEventEnvelope
  rfl

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
