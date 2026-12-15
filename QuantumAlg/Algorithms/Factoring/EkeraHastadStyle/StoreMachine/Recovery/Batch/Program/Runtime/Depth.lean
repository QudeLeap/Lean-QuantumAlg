/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Power.Setup.Runtime.Resources

/-! # Closed unit-event depth of the actual borrowed-modulus batch recovery -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine

open Execution ClassicalRoutines
open ClassicalRoutines.Modular.NativePower

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {N sourceWidth additionalMembers : Nat}

private lemma slot_unitDepth_le {coordinateWidth width : Nat}
    (offset : NumberTheory.IntegerPoint3)
    (refs : LatticeCandidateSlotMachine.Refs ctx coordinateWidth width)
    (path : (LatticeCandidateSlotMachine.runtimeInto (model := model) offset refs).Path) :
    (LatticeCandidateSlotMachine.runtimeInto (model := model) offset refs).depth
      (fun _ => 1) path ≤ LatticeCandidateSlotMachine.candidateSlotDepthBound
      coordinateWidth width offset := by
  have distance := LatticeCandidateDistancePrefix.candidateDistancePrefixInto_depth
    (model := model) offset refs.distance path.1
  have range := LatticeNearTargetScale.scaleInto_depth (model := model)
    refs.nearTarget path.2.1
  have exponent := LatticeCandidateExponent.candidateExponentInto_depth_le (model := model)
    refs.exponent path.2.2.1
  have power := Runtime.Borrowed.into_unitDepth_le (model := model) refs.power.modulus
    refs.power.generator refs.power.exponent refs.power.power path.2.2.2.1.1
  have select := LatticeCandidateSelector.candidateSelectorInto_depth_le (model := model)
    refs.selector path.2.2.2.2
  change (LatticeCandidateDistancePrefix.candidateDistancePrefixInto offset refs.distance).depth
      (fun _ => 1) path.1 +
    ((LatticeNearTargetScale.scaleInto refs.nearTarget).depth (fun _ => 1) path.2.1 +
      ((LatticeCandidateExponent.candidateExponentInto refs.exponent).depth
        (fun _ => 1) path.2.2.1 +
        (((Runtime.Borrowed.into (model := model) refs.power.modulus refs.power.generator
          refs.power.exponent refs.power.power).depth (fun _ => 1) path.2.2.2.1.1 + 1) +
          (LatticeCandidateSelector.candidateSelectorInto refs.selector).depth
            (fun _ => 1) path.2.2.2.2))) ≤ _
  rw [distance, range]
  unfold LatticeCandidateSlotMachine.candidateSlotDepthBound
    LatticeCandidateDistancePrefix.operationCount
  omega

private lemma offsets_unitDepth_le {coordinateWidth width : Nat}
    (refs : LatticeCandidateSlotMachine.Refs ctx coordinateWidth width)
    (offsets : List NumberTheory.IntegerPoint3)
    (path : (LatticeCandidateScan.runtimeOffsets (model := model) refs offsets).Path) :
    (LatticeCandidateScan.runtimeOffsets (model := model) refs offsets).depth
      (fun _ => 1) path ≤ LatticeCandidateScan.offsetsDepthBound coordinateWidth width offsets := by
  induction offsets with
  | nil => exact le_rfl
  | cons offset tail tailBound =>
    exact Nat.add_le_add (slot_unitDepth_le offset refs path.1) (tailBound path.2)

private lemma scan_unitDepth_le {m ell : Nat}
    (refs : LatticeCandidateSlotMachine.Refs ctx
      (RSA.ShortLogWidths.coordinateWidth N m ell) (modulusBits N))
    (path : (LatticeCandidateScanInitialized.runtimeInto (model := model) refs).Path) :
    (LatticeCandidateScanInitialized.runtimeInto (model := model) refs).depth (fun _ => 1)
      path ≤ LatticeCandidateScanInitialized.initializedScanDepthBound N m ell :=
  Nat.add_le_add
    (LatticeCandidateSelectorInit.clearAcceptedInto_depth (model := model)
      refs.selector.selection path.1).le
    (offsets_unitDepth_le refs LatticeCandidateScan.offsets.toList path.2)

/-- One complete pair charges the original reset, reduction, scan and quadratic decision. -/
def runtimePairDepthBound (N : Nat) : Nat :=
  13 + ((LatticePairNearestPlaneSavedTarget.operationBound N +
    ((shortLogBits N + 3) + (9 + 6 * modulusBits N))) +
    LatticeCandidateScanInitialized.initializedScanDepthBound N
      (shortLogBits N) (tradeoffBits N)) +
    (7 * QuadraticPrefix.discriminantWidth (LatticePairCandidateRecovery.Width N) + 38)

private lemma pair_unitDepth_le (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : LatticePairFactorRecovery.Refs ctx N)
    (path : (LatticePairReusableRecovery.runtimeInto (model := model) modulus refs).Path) :
    (LatticePairReusableRecovery.runtimeInto (model := model) modulus refs).depth (fun _ => 1)
      path ≤ runtimePairDepthBound N := by
  have reset := LatticePairRecoveryReset.into_depth (model := model) refs path.1
  have reduce := LatticePairNearestPlaneSavedTarget.pairToNearestPlaneSavedTargetInto_depth_le
    (model := model) refs.pair.pair path.2.1.1.1
  have constant := LatticeCandidateConstants.loadInto_depth (model := model)
    (shortLogBits N) refs.pair.constants path.2.1.1.2.1
  have setup := LatticeCandidateModularSetup.runtimeSetup_unitDepth_le
    (model := model) modulus refs.pair.setup path.2.1.1.2.2
  have scan := scan_unitDepth_le refs.pair.scan path.2.1.2
  have quadratic := QuadraticRecoveryGuarded.into_depth_le (model := model)
    refs.quadratic path.2.2
  change (LatticePairRecoveryReset.into (model := model) refs).depth (fun _ => 1) path.1 +
    (((LatticePairNearestPlaneSavedTarget.pairToNearestPlaneSavedTargetInto (model := model)
      refs.pair.pair).depth (fun _ => 1) path.2.1.1.1 +
      ((LatticeCandidateConstants.loadInto (model := model) (shortLogBits N)
        refs.pair.constants).depth (fun _ => 1) path.2.1.1.2.1 +
        (LatticeCandidateModularSetup.runtimeSetupInto (model := model) modulus
          refs.pair.setup).depth (fun _ => 1) path.2.1.1.2.2)) +
      (LatticeCandidateScanInitialized.runtimeInto (model := model) refs.pair.scan).depth
        (fun _ => 1) path.2.1.2 +
      (QuadraticRecoveryGuarded.into (model := model) refs.quadratic).depth
        (fun _ => 1) path.2.2) ≤ _
  rw [reset, constant]
  unfold runtimePairDepthBound
  omega

/-- The complete actual recovery charges one shared prefix and all original unordered pairs. -/
def runtimeDepthBound (N additionalMembers : Nat) : Nat :=
  (13 + 6 * modulusBits N) +
    ((5 + LatticePairRecoveryFold.PairCount additionalMembers * runtimePairDepthBound N) + 2)

private lemma body_unitDepth_le {topCtx inner : RuntimeCtx model.kind}
    (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : LatticeBatchRecoveryWorkspaceBody.Refs ctx topCtx inner N additionalMembers)
    (path : (LatticeBatchRecoveryWorkspaceBody.runtimeInto (model := model) modulus refs).Path) :
    (LatticeBatchRecoveryWorkspaceBody.runtimeInto (model := model) modulus refs).depth
      (fun _ => 1) path ≤ runtimeDepthBound N additionalMembers := by
  let stored := (refs.topTransport.compose refs.pairTransport).liftInput modulus
  let shared := LatticeBatchRecoveryWorkspaceBody.initializationRefs refs
  let endpoint := LatticeBatchRecoveryWorkspaceBody.endpointRefs refs
  have setup := LatticeCandidateModularSetup.runtimeSetup_unitDepth_le
    (model := model) stored shared.setup path.1.1
  have quadratic := QuadraticScratchInitialization.into_depth (model := model)
    (LatticeSharedQuadraticInitialization.modulusSource shared) shared.quadratic path.1.2
  have seed := LatticeEarlyFactorSeed.into_depth_le (model := model)
    endpoint.tail.parameter endpoint.tail.seed path.2.1.1
  have pairs := Circuit.forRange_depth_le (LatticePairRecoveryFold.PairCount additionalMembers)
    (fun index => LatticePairReusableRecovery.runtimeInto (model := model)
      stored (endpoint.tail.fold.pair index)) (runtimePairDepthBound N)
    (fun index selected => pair_unitDepth_le stored (endpoint.tail.fold.pair index) selected)
    path.2.1.2
  have output := LatticeBatchRecoveryOutput.into_depth_le (model := model)
    endpoint.output path.2.2
  change (LatticeCandidateModularSetup.runtimeSetupInto (model := model)
    stored shared.setup).depth (fun _ => 1) path.1.1 +
    (QuadraticScratchInitialization.into (model := model)
      (LatticeSharedQuadraticInitialization.modulusSource shared) shared.quadratic).depth
        (fun _ => 1) path.1.2 +
    (((LatticeEarlyFactorSeed.into (model := model) endpoint.tail.parameter
        endpoint.tail.seed).depth (fun _ => 1) path.2.1.1 +
      (LatticePairRecoveryFold.runtimeInto (model := model) stored endpoint.tail.fold).depth
        (fun _ => 1) path.2.1.2) +
      (LatticeBatchRecoveryOutput.into (model := model)
        endpoint.output).depth (fun _ => 1) path.2.2) ≤ _
  unfold runtimeDepthBound
  unfold LatticePairRecoveryFold.runtimeInto
  omega

/-- Lexical allocation adds no depth around the actual independent recovery bound. -/
lemma runtimeInto_unitDepth_le (input : Input N)
    (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (parameter : CInputRef ctx (ParameterShape N))
    (terminals : LatticePairRecoveryBatch.Terminals ctx N additionalMembers)
    (result : CWriteRef ctx (LatticeBatchRecoveryOutput.OutputShape N))
    (path : (runtimeInto (model := model) ctx input modulus parameter terminals result).Path) :
    (runtimeInto (model := model) ctx input modulus parameter terminals result).depth
      (fun _ => 1) path ≤ runtimeDepthBound N additionalMembers := by
  unfold runtimeInto runtimeCode at path ⊢
  refine LatticeBatchRecoveryWorkspace.withWorkspaces_depth_le ctx N
    (fun top _ topTransport _ cells pairTransport _ =>
      LatticeBatchRecoveryWorkspaceBody.runtimeInto (model := model) modulus
        (bodyRefs parameter terminals result top topTransport cells pairTransport))
    (fun _ => 1)
    (runtimeDepthBound N additionalMembers) ?_ path
  intro topCtx inner top topDistinct topTransport topSeparated cells pairTransport certificates
    selected
  exact body_unitDepth_le modulus
    (bodyRefs parameter terminals result top topTransport cells pairTransport) selected

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine
