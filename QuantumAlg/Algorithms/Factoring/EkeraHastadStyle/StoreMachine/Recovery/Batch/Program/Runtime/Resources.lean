/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Scan.Runtime.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Power.Setup.Runtime.Resources

/-! # Actual borrowed-modulus recovery coordinate budget -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine

open Execution ClassicalWorkspace ClassicalRoutines

noncomputable section

attribute [local irreducible] LatticeCandidateScan.offsets
attribute [local irreducible] QuadraticRecoveryGuarded.into

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {N sourceWidth additionalMembers : Nat}

omit [BitWord.Selected model] in
private lemma seq_pool_le {pre mid post : RuntimeCtx model.kind}
    (first : Circuit model pre mid) (second : Circuit model mid post)
    (path : (first.seq second).Path) {firstPool secondPool : ResourcePool model}
    (firstBound : first.resourcePool path.1 ≤ firstPool)
    (secondBound : second.resourcePool path.2 ≤ secondPool) :
    (first.seq second).resourcePool path ≤ firstPool + secondPool := by
  change ResourcePool.ofList (first.eventTrace path.1 ++ second.eventTrace path.2) ≤ _
  rw [ResourcePool.ofList_append]
  exact add_le_add firstBound secondBound

omit [BitWord.Selected model] in
private def PoolBound {pre post : RuntimeCtx model.kind} (code : Circuit model pre post)
    (budget : ResourcePool model) : Prop :=
  ∀ path, code.resourcePool path ≤ budget

omit [BitWord.Selected model] in
private lemma PoolBound.seq {pre mid post : RuntimeCtx model.kind}
    (first : Circuit model pre mid) (second : Circuit model mid post)
    {firstPool secondPool : ResourcePool model}
    (firstBound : PoolBound first firstPool) (secondBound : PoolBound second secondPool) :
    PoolBound (first.seq second) (firstPool + secondPool) :=
  fun path => seq_pool_le first second path (firstBound path.1) (secondBound path.2)

private def runtimeSharedEnvelope (N sourceWidth : Nat) : ResourcePool model :=
  LatticeCandidateModularSetup.runtimeSetupEnvelope model sourceWidth (modulusBits N) +
    QuadraticScratchInitialization.eventEnvelope N

private def runtimePairPrefixEnvelope (N sourceWidth : Nat) : ResourcePool model :=
  LatticePairNearestPlaneSavedTarget.eventEnvelope N +
    (ResourcePool.ofList
      (LatticeCandidateConstants.loadTrace (shortLogBits N) (LatticePairCandidateRecovery.Width N))
      + LatticeCandidateModularSetup.runtimeSetupEnvelope model sourceWidth (modulusBits N))

private def runtimeScanEnvelope (N : Nat) : ResourcePool model :=
  LatticeCandidateSelectorInit.clearAcceptedEventEnvelope model +
    LatticeCandidateScan.runtimeOffsetsEnvelope model (LatticePairCandidateRecovery.Width N)
      (modulusBits N) LatticeCandidateScan.offsets.toList

private def runtimePairEnvelope (N sourceWidth : Nat) : ResourcePool model :=
  LatticePairRecoveryReset.resetEventEnvelope N +
    ((runtimePairPrefixEnvelope N sourceWidth + runtimeScanEnvelope N) +
        QuadraticRecoveryGuarded.eventEnvelope (LatticePairCandidateRecovery.Width N))

private def runtimePairsEnvelope (N sourceWidth additionalMembers : Nat) : ResourcePool model :=
  ResourcePool.scale (LatticePairRecoveryFold.PairCount additionalMembers)
    (runtimePairEnvelope N sourceWidth)

/-- Independent native allowances of the physical setup, all unordered pairs and output. -/
def runtimeEventEnvelope (N sourceWidth additionalMembers : Nat) : ResourcePool model :=
  runtimeSharedEnvelope N sourceWidth +
    ((LatticeEarlyFactorSeed.eventEnvelope N + runtimePairsEnvelope N sourceWidth additionalMembers)
      + LatticeBatchRecoveryOutput.eventEnvelope N)

private lemma runtimeShared_pool_le (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : LatticeSharedQuadraticInitialization.Refs ctx N)
    (path : (LatticeSharedQuadraticInitialization.runtimeInto (model := model) modulus refs).Path) :
    (LatticeSharedQuadraticInitialization.runtimeInto (model := model) modulus refs).resourcePool
      path ≤ runtimeSharedEnvelope N sourceWidth := by
  unfold LatticeSharedQuadraticInitialization.runtimeInto runtimeSharedEnvelope
  exact seq_pool_le _ _ path
    (LatticeCandidateModularSetup.runtimeSetup_pool_le modulus refs.setup path.1)
    (QuadraticScratchInitialization.into_resourcePool
      (LatticeSharedQuadraticInitialization.modulusSource refs) refs.quadratic path.2).le

private lemma runtimePairPrefix_pool_le (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : LatticePairCandidateRecovery.Refs ctx N)
    (path : (LatticePairCandidateRecovery.runtimePrefixInto (model := model) modulus refs).Path) :
    (LatticePairCandidateRecovery.runtimePrefixInto (model := model) modulus refs).resourcePool
      path ≤ runtimePairPrefixEnvelope N sourceWidth := by
  unfold LatticePairCandidateRecovery.runtimePrefixInto runtimePairPrefixEnvelope
  exact seq_pool_le _ _ path
    (LatticePairNearestPlaneSavedTarget.pairToNearestPlaneSavedTargetInto_pool_le
      refs.pair path.1)
    (seq_pool_le _ _ path.2
      (LatticeCandidateConstants.loadInto_resourcePool (shortLogBits N) refs.constants
        path.2.1).le
      (LatticeCandidateModularSetup.runtimeSetup_pool_le modulus refs.setup path.2.2))

private lemma runtimeScan_pool_le (refs : LatticePairCandidateRecovery.Refs ctx N) :
    PoolBound (LatticeCandidateScanInitialized.runtimeInto (model := model) refs.scan)
      (runtimeScanEnvelope N) := by
  let clears := LatticeCandidateSelectorInit.clearAcceptedInto (model := model)
    refs.scan.selector.selection
  let scan := LatticeCandidateScan.runtimeInto (model := model) refs.scan
  exact PoolBound.seq clears scan
    (fun path => (LatticeCandidateSelectorInit.clearAcceptedInto_resourcePool
      refs.scan.selector.selection path).le)
    (LatticeCandidateScan.runtimeInto_pool_le (model := model)
      (coordinateWidth := LatticePairCandidateRecovery.Width N) (modulusWidth := modulusBits N)
      refs.scan)

private lemma checked_pool_le {width : Nat} (guardRefs : QuadraticRecoveryGuarded.Refs ctx width)
    (candidate : Circuit model ctx ctx) (budget : ResourcePool model)
    (bounded : PoolBound candidate budget) :
    PoolBound (candidate.seq (QuadraticRecoveryGuarded.into (model := model) guardRefs))
      (budget + QuadraticRecoveryGuarded.eventEnvelope (model := model) width) := by
  let guard := QuadraticRecoveryGuarded.into (model := model) guardRefs
  intro path
  exact seq_pool_le candidate guard path (bounded path.1)
    (QuadraticRecoveryGuarded.into_pool_le (model := model) guardRefs path.2)

private lemma runtimePair_pool_le (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : LatticePairFactorRecovery.Refs ctx N) :
    PoolBound (LatticePairReusableRecovery.runtimeInto (model := model) modulus refs)
      (runtimePairEnvelope N sourceWidth) := by
  let candidate := LatticePairCandidateRecovery.runtimeInto (model := model) modulus refs.pair
  let guard := QuadraticRecoveryGuarded.into (model := model) refs.quadratic
  let setup := LatticePairCandidateRecovery.runtimePrefixInto (model := model) modulus refs.pair
  let scan := LatticeCandidateScanInitialized.runtimeInto (model := model) refs.pair.scan
  let reset := LatticePairRecoveryReset.into (model := model) refs
  let prefixPool : ResourcePool model := runtimePairPrefixEnvelope N sourceWidth
  let scanPool : ResourcePool model := runtimeScanEnvelope N
  have selected : PoolBound candidate (prefixPool + scanPool) :=
    PoolBound.seq (firstPool := prefixPool) (secondPool := scanPool) setup scan
      (runtimePairPrefix_pool_le modulus refs.pair)
      (runtimeScan_pool_le (model := model) (N := N) refs.pair)
  have checked := @checked_pool_le model _ ctx (LatticePairCandidateRecovery.Width N)
    refs.quadratic candidate (prefixPool + scanPool) selected
  exact PoolBound.seq reset (candidate.seq guard)
    (LatticePairRecoveryReset.into_pool_le refs) checked

private lemma runtimePairs_pool_le (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : LatticePairRecoveryFold.Refs ctx N additionalMembers)
    (path : (LatticePairRecoveryFold.runtimeInto (model := model) modulus refs).Path) :
    (LatticePairRecoveryFold.runtimeInto (model := model) modulus refs).resourcePool
      path ≤ runtimePairsEnvelope N sourceWidth additionalMembers := by
  unfold LatticePairRecoveryFold.runtimeInto runtimePairsEnvelope
  exact Circuit.forRange_pool_le (LatticePairRecoveryFold.PairCount additionalMembers) _ _
    (fun index => runtimePair_pool_le modulus (refs.pair index)) path

private lemma runtimeBody_pool_le {topCtx inner : RuntimeCtx model.kind}
    (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : LatticeBatchRecoveryWorkspaceBody.Refs ctx topCtx inner N additionalMembers)
    (path : (LatticeBatchRecoveryWorkspaceBody.runtimeInto (model := model) modulus refs).Path) :
    (LatticeBatchRecoveryWorkspaceBody.runtimeInto (model := model) modulus refs).resourcePool
      path ≤ runtimeEventEnvelope N sourceWidth additionalMembers := by
  let stored := LatticeBatchRecoveryWorkspaceBody.liveModulus refs modulus
  let endpoint := LatticeBatchRecoveryWorkspaceBody.endpointRefs refs
  have seeded := LatticeEarlyFactorSeed.into_pool_le endpoint.tail.parameter endpoint.tail.seed
    path.2.1.1
  have pairs := runtimePairs_pool_le stored endpoint.tail.fold path.2.1.2
  have transferred := LatticeBatchRecoveryOutput.into_pool_le endpoint.output path.2.2
  have first := runtimeShared_pool_le stored
    (LatticeBatchRecoveryWorkspaceBody.initializationRefs refs) path.1
  exact seq_pool_le _ _ path first
    (seq_pool_le _ _ path.2 (seq_pool_le _ _ path.2.1 seeded pairs) transferred)

/-- Every held-modulus recovery path pays the complete paid runtime coordinate budget. -/
lemma runtimeInto_pool_le (input : Input N) (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (parameter : CInputRef ctx (ParameterShape N))
    (terminals : LatticePairRecoveryBatch.Terminals ctx N additionalMembers)
    (result : CWriteRef ctx (LatticeBatchRecoveryOutput.OutputShape N))
    (path : (runtimeInto (model := model) ctx input modulus parameter terminals result).Path) :
    (runtimeInto (model := model) ctx input modulus parameter terminals result).resourcePool
        path ≤ runtimeEventEnvelope N sourceWidth additionalMembers := by
  unfold runtimeInto runtimeCode at path ⊢
  refine LatticeBatchRecoveryWorkspace.withWorkspaces_pool_le ctx N
    (fun top _ topTransport _ cells pairTransport _ =>
      LatticeBatchRecoveryWorkspaceBody.runtimeInto (model := model) modulus
        (bodyRefs parameter terminals result top topTransport cells pairTransport))
    (runtimeEventEnvelope N sourceWidth additionalMembers) ?_ path
  intro _ _ top _ topTransport _ cells pairTransport _ selected
  exact runtimeBody_pool_le modulus
    (bodyRefs parameter terminals result top topTransport cells pairTransport) selected

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine
