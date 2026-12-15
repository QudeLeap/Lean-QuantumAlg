/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Shared.Initialization
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Power.Setup.Runtime

/-! # Paid shared quadratic initialization from the caller's actual modulus -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeSharedQuadraticInitialization

open Execution ClassicalRoutines
noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel}
  {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {N sourceWidth : Nat}

/-- Actual modular input preparation supplies the unchanged quadratic initializer. -/
def runtimeInto (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) : Circuit model ctx ctx :=
  (LatticeCandidateModularSetup.runtimeSetupInto modulus refs.setup).seq
    (QuadraticScratchInitialization.into (modulusSource refs) refs.quadratic)

/-- Complete actual prefix record in chronological order. -/
def runtimeStep (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) (before : Store ctx) :
    Store ctx × (runtimeInto (model := model) modulus refs).Path :=
  Circuit.sequenceStoreRecord
    (LatticeCandidateModularSetup.runtimeSetupInto modulus refs.setup)
    (QuadraticScratchInitialization.into (modulusSource refs) refs.quadratic)
    (LatticeCandidateModularSetup.runtimeSetupStep modulus refs.setup)
    (QuadraticScratchInitialization.step (modulusSource refs) refs.quadratic) before

/-- The two paid stages execute the real record over the original reference and history. -/
lemma runtimeInto_execute (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (runtimeInto modulus refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := runtimeStep (model := model) modulus refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) :=
  Circuit.execute_sequenceStoreRecord (environment := environment) _ _ _ _
    (LatticeCandidateModularSetup.runtimeSetup_execute modulus refs.setup)
    (QuadraticScratchInitialization.into_execute (modulusSource refs) refs.quadratic)
    Reference state

/-- At the represented modulus, the unchanged second stage sees the entire original store. -/
lemma runtimeStep_store_agrees (input : Input N)
    (modulus : CInputRef ctx (.unsignedWord sourceWidth)) (refs : Refs ctx N)
    (separation : Separation refs) (before : Store ctx)
    (stored : (before.read modulus).toNat = N)
    (free : refs.setup.generator.key ∉ modulus.storageKeys) :
    (runtimeStep (model := model) modulus refs before).1 =
      (step (model := model) input refs before).1 := by
  rw [runtimeStep, Circuit.sequenceStoreRecord_store, step_store,
    LatticeCandidateModularSetup.runtimeSetup_store_agrees input modulus refs.setup
      separation.setup before stored free]

/-- Actual shared initialization preserves every structurally disjoint read. -/
lemma runtimeInto_callerFrame (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) (before : Store ctx) {shape : CShape} (other : CInputRef ctx shape)
    (avoids : CallerFrameAvoids refs other) :
    (runtimeStep (model := model) modulus refs before).1.read other = before.read other := by
  rw [runtimeStep, Circuit.sequenceStoreRecord_store]
  exact (QuadraticScratchInitialization.into_callerFrame (modulusSource refs) refs.quadratic
    _ other avoids.quadratic).trans
    (LatticeCandidateModularSetup.runtimeSetup_callerFrame modulus refs.setup before
      other avoids.setup)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeSharedQuadraticInitialization
