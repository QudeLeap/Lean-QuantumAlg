/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Pair.Candidate.Program
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Power.Setup.Runtime
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Scan.Runtime

/-! # Actual pair reduction and the borrowed-modulus refresh -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticePairCandidateRecovery

open Execution

noncomputable section

variable {model : ExecutionModel}
  {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {N sourceWidth : Nat}

local instance {α : Type} : DecidableEq α := Classical.decEq α

private def runtimeSharedInto (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) : Circuit model ctx ctx :=
  (LatticeCandidateConstants.loadInto (shortLogBits N) refs.constants).seq
    (LatticeCandidateModularSetup.runtimeSetupInto modulus refs.setup)

private def runtimeSharedStep (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) (before : Store ctx) :
    Store ctx × (runtimeSharedInto (model := model) modulus refs).Path :=
  Circuit.sequenceStoreRecord
    (LatticeCandidateConstants.loadInto (shortLogBits N) refs.constants)
    (LatticeCandidateModularSetup.runtimeSetupInto modulus refs.setup)
    (LatticeCandidateConstants.loadStep (shortLogBits N) refs.constants)
    (LatticeCandidateModularSetup.runtimeSetupStep modulus refs.setup) before

/-- Pair reduction refreshes the original constants and powers using the real stored modulus. -/
def runtimePrefixInto (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) : Circuit model ctx ctx :=
  (LatticePairNearestPlaneSavedTarget.pairToNearestPlaneSavedTargetInto refs.pair).seq
    (runtimeSharedInto modulus refs)

/-- The actual pair reduction, constant loading and modular preparation record. -/
noncomputable def runtimePrefixStep (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) (before : Store ctx) :
    Store ctx × (runtimePrefixInto (model := model) modulus refs).Path :=
  Circuit.sequenceStoreRecord
    (LatticePairNearestPlaneSavedTarget.pairToNearestPlaneSavedTargetInto refs.pair)
    (runtimeSharedInto modulus refs)
    (LatticePairNearestPlaneSavedTarget.savedTargetStep refs.pair)
    (runtimeSharedStep modulus refs) before

/-- Actual native pair refresh retains all quantum-reference blocks. -/
lemma runtimePrefixInto_execute (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (runtimePrefixInto modulus refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := runtimePrefixStep (model := model) modulus refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  refine Circuit.execute_sequenceStoreRecord (environment := environment) _ _ _ _
    (LatticePairNearestPlaneSavedTarget.pairToNearestPlaneSavedTargetInto_execute refs.pair)
    ?_ Reference state
  intro reference history _ current
  exact Circuit.execute_sequenceStoreRecord (environment := environment) _ _ _ _
    (LatticeCandidateConstants.loadInto_execute (shortLogBits N) refs.constants)
    (LatticeCandidateModularSetup.runtimeSetup_execute modulus refs.setup) reference current

/-- Compare the full actual prefix stores after the original caller read has survived reduction. -/
lemma runtimePrefix_store_agrees (input : Input N)
    (modulus : CInputRef ctx (.unsignedWord sourceWidth)) (refs : Refs ctx N)
    (separation : Separation refs) (before : Store ctx)
    (pairAvoids : LatticePairNearestPlaneSavedTarget.CallerFrameAvoids refs.pair modulus)
    (zeroFree : refs.constants.zero.key ∉ modulus.storageKeys)
    (upperFree : refs.constants.upperBound.key ∉ modulus.storageKeys)
    (generatorFree : refs.setup.generator.key ∉ modulus.storageKeys)
    (modulusValue : (before.read modulus).toNat = N) :
    (runtimePrefixStep (model := model) modulus refs before).1 =
      (prefixStep (model := model) input refs before).1 := by
  let reduced := (LatticePairNearestPlaneSavedTarget.savedTargetStep (model := model)
    refs.pair before).1
  let constants := (LatticeCandidateConstants.loadStep (model := model) (shortLogBits N)
    refs.constants reduced).1
  have reducedModulus :=
    LatticePairNearestPlaneSavedTarget.pairToNearestPlaneSavedTargetInto_callerFrame
      refs.pair before modulus pairAvoids
  have constantsModulus : constants.read modulus = before.read modulus :=
    (LatticeCandidateConstants.loadInto_callerFrame (shortLogBits N) refs.constants reduced
      modulus zeroFree upperFree).trans reducedModulus
  have agreement := LatticeCandidateModularSetup.runtimeSetup_store_agrees
    (model := model) input modulus refs.setup separation.setup constants
    ((congrArg CShape.Value.toNat constantsModulus).trans modulusValue) generatorFree
  rw [runtimePrefixStep, Circuit.sequenceStoreRecord_store, runtimeSharedStep,
    Circuit.sequenceStoreRecord_store, prefixStep_store, sharedStep_store]
  exact agreement

/-- The true fresh-constant prefix feeds the original scan with its actual internal modulus. -/
def runtimeInto (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) : Circuit model ctx ctx :=
  (runtimePrefixInto modulus refs).seq (LatticeCandidateScanInitialized.runtimeInto refs.scan)

/-- The runtime pair record contains the true prefix and the entire scan. -/
def runtimeStep (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) (before : Store ctx) :
    Store ctx × (runtimeInto (model := model) modulus refs).Path :=
  Circuit.sequenceStoreRecord (runtimePrefixInto modulus refs)
    (LatticeCandidateScanInitialized.runtimeInto refs.scan)
    (runtimePrefixStep modulus refs) (LatticeCandidateScanInitialized.runtimeStep refs.scan) before

lemma runtimeInto_execute (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (runtimeInto modulus refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := runtimeStep (model := model) modulus refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) :=
  Circuit.execute_sequenceStoreRecord (environment := environment) _ _ _ _
    (runtimePrefixInto_execute modulus refs)
    (LatticeCandidateScanInitialized.runtimeInto_execute refs.scan) Reference state

lemma runtimeInto_callerFrame (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) (before : Store ctx) {shape : CShape} (other : CInputRef ctx shape)
    (free : CallerFrameAvoids refs other) :
    (runtimeStep (model := model) modulus refs before).1.read other = before.read other := by
  rw [runtimeStep, Circuit.sequenceStoreRecord_store, runtimePrefixStep,
    Circuit.sequenceStoreRecord_store, runtimeSharedStep, Circuit.sequenceStoreRecord_store]
  exact (LatticeCandidateScanInitialized.runtimeInto_callerFrame refs.scan _ other free.scan).trans
    ((LatticeCandidateModularSetup.runtimeSetup_callerFrame modulus refs.setup _ other
      free.setup).trans
      ((LatticeCandidateConstants.loadInto_callerFrame (shortLogBits N) refs.constants _ other
        free.constants.1 free.constants.2).trans
        (LatticePairNearestPlaneSavedTarget.pairToNearestPlaneSavedTargetInto_callerFrame
          refs.pair before other free.pair)))

lemma runtimeStep_store_agrees (input : Input N)
    (modulus : CInputRef ctx (.unsignedWord sourceWidth)) (refs : Refs ctx N)
    (separation : Separation refs) (before : Store ctx) (free : CallerFrameAvoids refs modulus)
    (modulusValue : (before.read modulus).toNat = N) :
    (runtimeStep (model := model) modulus refs before).1 = (recoveryStep input refs before).1 := by
  let reduced := (LatticePairNearestPlaneSavedTarget.savedTargetStep (model := model)
    refs.pair before).1
  let constants := (LatticeCandidateConstants.loadStep (model := model) (shortLogBits N)
    refs.constants reduced).1
  let prepared := (LatticeCandidateModularSetup.prepareStep (model := model)
    refs.setup constants).1
  have prefixAgreement := runtimePrefix_store_agrees (model := model) input modulus refs
    separation before free.pair free.constants.1 free.constants.2 (free.setup .generator)
    modulusValue
  have modulusAfter : ((prefixStep (model := model) input refs before).1.read
      refs.scan.power.modulus).toNat = N := by
    rw [prefixStep_store, sharedStep_store, refs.scanModulus]
    exact (congrArg CShape.Value.toNat
      (LatticeCandidateModularSetup.powerInto_callerFrame (model := model) input refs.setup
        prepared (LatticeCandidateModularSetup.writeInput refs.setup.modulus)
        (LatticeCandidateModularSetup.mutable_avoids refs.setup separation.setup
          refs.setup.modulus .modulus .targetPower rfl (by decide)))).trans
        (LatticeCandidateModularSetup.prepareInto_correct (model := model) input refs.setup
          separation.setup constants).modulus
  rw [runtimeStep, Circuit.sequenceStoreRecord_store, recoveryStep_store, prefixAgreement]
  exact LatticeCandidateScanInitialized.runtimeStep_store_agrees input refs.scan
    separation.scanFrames _ modulusAfter

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticePairCandidateRecovery
