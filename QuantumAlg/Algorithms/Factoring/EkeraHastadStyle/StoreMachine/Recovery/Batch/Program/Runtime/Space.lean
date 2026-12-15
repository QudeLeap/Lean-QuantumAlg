/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Scan.Runtime.Space
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Power.Setup.Runtime.Resources
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Borrowed.Resources

/-! # Peak recovery space with a shared read-only modulus -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine

open Execution ClassicalRoutines.Modular.NativePower

noncomputable section

attribute [local irreducible] LatticeCandidateScan.offsets

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind}

private def Fits (width : Nat) (code : Circuit model ctx ctx) : Prop :=
  ∀ path, PowerSpaceFits width code path

private lemma Fits.seq (width : Nat) (first second : Circuit model ctx ctx)
    (left : Fits width first) (right : Fits width second) : Fits width (first.seq second) :=
  fun path => PowerSpaceFits.seq first second path (left path.1) (right path.2)

private lemma Fits.fixed (width : Nat) (code : Circuit model ctx ctx)
    (resident : ∀ path, code.peakResidentSpace path ≤ ctx.residentSpace)
    (auxiliary : ∀ path, code.peakAuxiliarySpace path ≤ ctx.auxiliarySpace) : Fits width code :=
  fun path => powerSpaceFits_of_noAllocation width code path (resident path) (auxiliary path)

variable [BitWord.Selected model] {N sourceWidth additionalMembers : Nat}

private lemma runtimeShared_space_le (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : LatticeSharedQuadraticInitialization.Refs ctx N) :
    Fits (modulusBits N) (LatticeSharedQuadraticInitialization.runtimeInto
      (model := model) modulus refs) := by
  let setup := LatticeCandidateModularSetup.runtimeSetupInto (model := model)
    modulus refs.setup
  let source := LatticeSharedQuadraticInitialization.modulusSource refs
  let constants := QuadraticScratchInitialization.into (model := model) source refs.quadratic
  exact Fits.seq (modulusBits N) setup constants
    (LatticeCandidateModularSetup.runtimeSetup_space_le modulus refs.setup)
    (Fits.fixed (modulusBits N) constants
      (QuadraticScratchInitialization.into_resident_le source refs.quadratic)
      (QuadraticScratchInitialization.into_auxiliary_le source refs.quadratic))

private lemma runtimePairPrefix_space_le (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : LatticePairCandidateRecovery.Refs ctx N) :
    Fits (modulusBits N) (LatticePairCandidateRecovery.runtimePrefixInto
      (model := model) modulus refs) := by
  let rows := LatticePairNearestPlaneSavedTarget.pairToNearestPlaneSavedTargetInto
    (model := model) refs.pair
  let constants := LatticeCandidateConstants.loadInto (model := model) (shortLogBits N)
    refs.constants
  let prepare := LatticeCandidateModularSetup.runtimeSetupInto (model := model) modulus refs.setup
  have rowBound := Fits.fixed (modulusBits N) rows
    (LatticePairNearestPlaneSavedTarget.pairToNearestPlaneSavedTargetInto_resident_le refs.pair)
    (LatticePairNearestPlaneSavedTarget.pairToNearestPlaneSavedTargetInto_auxiliary_le refs.pair)
  have constantBound := Fits.fixed (modulusBits N) constants
    (LatticeCandidateConstants.loadInto_resident_le (shortLogBits N) refs.constants)
    (LatticeCandidateConstants.loadInto_auxiliary_le (shortLogBits N) refs.constants)
  have prepared : Fits (modulusBits N) prepare :=
    LatticeCandidateModularSetup.runtimeSetup_space_le modulus refs.setup
  exact Fits.seq (modulusBits N) rows (constants.seq prepare) rowBound
    (Fits.seq (modulusBits N) constants prepare constantBound prepared)

private lemma runtimePair_space_le (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : LatticePairFactorRecovery.Refs ctx N) :
    Fits (modulusBits N)
      (LatticePairReusableRecovery.runtimeInto (model := model) modulus refs) := by
  let reset := LatticePairRecoveryReset.into (model := model) refs
  let guard := QuadraticRecoveryGuarded.into (model := model) refs.quadratic
  let candidate := LatticePairCandidateRecovery.runtimeInto (model := model) modulus refs.pair
  let beforeChecks := LatticePairCandidateRecovery.runtimePrefixInto (model := model)
    modulus refs.pair
  let clear := LatticeCandidateSelectorInit.clearAcceptedInto (model := model)
    refs.pair.scan.selector.selection
  let scan := LatticeCandidateScan.runtimeInto (model := model) refs.pair.scan
  have resetBound := Fits.fixed (modulusBits N) reset
    (LatticePairRecoveryReset.into_resident_le refs)
    (LatticePairRecoveryReset.into_auxiliary_le refs)
  have guardBound := Fits.fixed (modulusBits N) guard
    (QuadraticRecoveryGuarded.into_resident_le refs.quadratic)
    (QuadraticRecoveryGuarded.into_auxiliary_le refs.quadratic)
  have clearBound := Fits.fixed (modulusBits N) clear
    (LatticeCandidateSelectorInit.clearAcceptedInto_resident_le refs.pair.scan.selector.selection)
    (LatticeCandidateSelectorInit.clearAcceptedInto_auxiliary_le refs.pair.scan.selector.selection)
  have scanned := Fits.seq (modulusBits N) clear scan clearBound
    (LatticeCandidateScan.runtimeInto_space_le refs.pair.scan)
  have checked := Fits.seq (modulusBits N) beforeChecks (clear.seq scan)
    (runtimePairPrefix_space_le modulus refs.pair) scanned
  have recovered := Fits.seq (modulusBits N) candidate guard checked guardBound
  exact Fits.seq (modulusBits N) reset (candidate.seq guard) resetBound recovered

private lemma runtimePairs_space_le (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : LatticePairRecoveryFold.Refs ctx N additionalMembers) :
    Fits (modulusBits N) (LatticePairRecoveryFold.runtimeInto (model := model) modulus refs) := by
  intro path
  let step := fun index : Fin (LatticePairRecoveryFold.PairCount additionalMembers) =>
    LatticePairReusableRecovery.runtimeInto (model := model) modulus (refs.pair index)
  exact ⟨Circuit.forRange_resident_le _ step _ (le_add_of_nonneg_right zero_le)
      (fun i path => (runtimePair_space_le modulus (refs.pair i) path).1) path,
    Circuit.forRange_auxiliary_le _ step _ (le_add_of_nonneg_right zero_le)
      (fun i path => (runtimePair_space_le modulus (refs.pair i) path).2) path⟩

private lemma runtimeBody_space_le {topCtx inner : RuntimeCtx model.kind}
    (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : LatticeBatchRecoveryWorkspaceBody.Refs ctx topCtx inner N additionalMembers) :
    Fits (modulusBits N) (LatticeBatchRecoveryWorkspaceBody.runtimeInto
      (model := model) modulus refs) := by
  let stored := LatticeBatchRecoveryWorkspaceBody.liveModulus refs modulus
  let endpoint := LatticeBatchRecoveryWorkspaceBody.endpointRefs refs
  let setup := LatticeSharedQuadraticInitialization.runtimeInto
    (model := model) stored (LatticeBatchRecoveryWorkspaceBody.initializationRefs refs)
  let seed := LatticeEarlyFactorSeed.into (model := model) endpoint.tail.parameter
    endpoint.tail.seed
  let pairs := LatticePairRecoveryFold.runtimeInto (model := model) stored endpoint.tail.fold
  let pack := LatticeBatchRecoveryOutput.into (model := model) endpoint.output
  have seedBound := Fits.fixed (modulusBits N) seed
    (LatticeEarlyFactorSeed.into_resident_le endpoint.tail.parameter endpoint.tail.seed)
    (LatticeEarlyFactorSeed.into_auxiliary_le endpoint.tail.parameter endpoint.tail.seed)
  have packBound := Fits.fixed (modulusBits N) pack
    (LatticeBatchRecoveryOutput.into_resident_le endpoint.output)
    (LatticeBatchRecoveryOutput.into_auxiliary_le endpoint.output)
  have complete := Fits.seq (modulusBits N) seed pairs seedBound
    (runtimePairs_space_le stored endpoint.tail.fold)
  exact Fits.seq (modulusBits N) setup ((seed.seq pairs).seq pack)
    (runtimeShared_space_le stored (LatticeBatchRecoveryWorkspaceBody.initializationRefs refs))
    (Fits.seq (modulusBits N) (seed.seq pairs) pack complete packBound)

/-- The whole allocated recovery and a single modular power share the original modulus. -/
def runtimeRecoverySpace (kind : ProblemKind) (N : Nat) : SpacePool kind :=
  LatticeBatchRecoveryWorkspace.allocationSpace N + Runtime.Borrowed.scratch kind (modulusBits N)

/-- Bound the resident peak through the actual fixed workspaces. -/
lemma runtimeInto_resident_le (input : Input N)
    (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (parameter : CInputRef ctx (ParameterShape N))
    (terminals : LatticePairRecoveryBatch.Terminals ctx N additionalMembers)
    (result : CWriteRef ctx (LatticeBatchRecoveryOutput.OutputShape N))
    (path : (runtimeInto (model := model) ctx input modulus parameter terminals result).Path) :
    (runtimeInto (model := model) ctx input modulus parameter terminals result).peakResidentSpace
      path ≤ runtimeRecoverySpace model.kind N + ctx.residentSpace := by
  unfold runtimeInto runtimeCode at path ⊢
  refine LatticeBatchRecoveryWorkspace.withWorkspaces_resident_le ctx N
    (fun top _ topTransport _ cells pairTransport _ =>
      LatticeBatchRecoveryWorkspaceBody.runtimeInto (model := model) modulus
        (bodyRefs parameter terminals result top topTransport cells pairTransport))
    (Runtime.Borrowed.scratch model.kind (modulusBits N)) ?_ path
  intro _ _ top _ topTransport _ cells pairTransport _ selected
  have actual := (runtimeBody_space_le modulus
    (bodyRefs parameter terminals result top topTransport cells pairTransport) selected).1
  exact actual.trans_eq (add_comm _ _)

/-- The same real workspace allocation preserves the original independent auxiliary capacity. -/
lemma runtimeInto_auxiliary_le (input : Input N)
    (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (parameter : CInputRef ctx (ParameterShape N))
    (terminals : LatticePairRecoveryBatch.Terminals ctx N additionalMembers)
    (result : CWriteRef ctx (LatticeBatchRecoveryOutput.OutputShape N))
    (path : (runtimeInto (model := model) ctx input modulus parameter terminals result).Path) :
    (runtimeInto (model := model) ctx input modulus parameter terminals result).peakAuxiliarySpace
      path ≤ runtimeRecoverySpace model.kind N + ctx.auxiliarySpace := by
  unfold runtimeInto runtimeCode at path ⊢
  refine LatticeBatchRecoveryWorkspace.withWorkspaces_auxiliary_le ctx N
    (fun top _ topTransport _ cells pairTransport _ =>
      LatticeBatchRecoveryWorkspaceBody.runtimeInto (model := model) modulus
        (bodyRefs parameter terminals result top topTransport cells pairTransport))
    (Runtime.Borrowed.scratch model.kind (modulusBits N)) ?_ path
  intro _ _ top _ topTransport _ cells pairTransport _ selected
  have actual := (runtimeBody_space_le modulus
    (bodyRefs parameter terminals result top topTransport cells pairTransport) selected).2
  exact actual.trans_eq (add_comm _ _)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine
