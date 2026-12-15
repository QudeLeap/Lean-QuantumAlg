/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Endpoint.Runtime
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Workspace.Body.Correctness
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Workspace.Body.Preservation
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Shared.Initialization.Runtime

/-! # Actual allocated recovery body with the transported caller modulus -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeBatchRecoveryWorkspaceBody

open Execution
open ClassicalRoutines
noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel}
  {environment : model.Environment} [BitWord.Selected model]
  {root topCtx inner : RuntimeCtx model.kind} {N additionalMembers sourceWidth : Nat}

private abbrev liveModulus (refs : Refs root topCtx inner N additionalMembers)
    (modulus : CInputRef root (.unsignedWord sourceWidth)) :=
  (refs.topTransport.compose refs.pairTransport).liftInput modulus

/-- The same transported caller modulus feeds the prefix and all original pairs. -/
def runtimeInto (modulus : CInputRef root (.unsignedWord sourceWidth))
    (refs : Refs root topCtx inner N additionalMembers) : Circuit model inner inner :=
  (LatticeSharedQuadraticInitialization.runtimeInto
    (liveModulus refs modulus) (initializationRefs refs)).seq
      (LatticeBatchRecoveryEndpoint.runtimeInto (liveModulus refs modulus) (endpointRefs refs))

/-- Full real scoped record, with the actual endpoint receiving the real prefix store. -/
def runtimeStep (modulus : CInputRef root (.unsignedWord sourceWidth))
    (refs : Refs root topCtx inner N additionalMembers) (before : Store inner) :
    Store inner × (runtimeInto (model := model) modulus refs).Path :=
  Circuit.sequenceStoreRecord
    (LatticeSharedQuadraticInitialization.runtimeInto
      (liveModulus refs modulus) (initializationRefs refs))
    (LatticeBatchRecoveryEndpoint.runtimeInto (liveModulus refs modulus) (endpointRefs refs))
    (LatticeSharedQuadraticInitialization.runtimeStep
      (liveModulus refs modulus) (initializationRefs refs))
    (LatticeBatchRecoveryEndpoint.runtimeStep (liveModulus refs modulus) (endpointRefs refs))
    before

/-- Both real stages execute the actual chronological record on all histories. -/
lemma runtimeInto_execute (modulus : CInputRef root (.unsignedWord sourceWidth))
    (refs : Refs root topCtx inner N additionalMembers)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State inner Reference (model.HiddenState × History)) :
    (runtimeInto modulus refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := runtimeStep (model := model) modulus refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) :=
  Circuit.execute_sequenceStoreRecord (environment := environment) _ _ _ _
    (LatticeSharedQuadraticInitialization.runtimeInto_execute
      (liveModulus refs modulus) (initializationRefs refs))
    (LatticeBatchRecoveryEndpoint.runtimeInto_execute
      (liveModulus refs modulus) (endpointRefs refs)) Reference state

/-- The actual final store preserves every read outside both real stages' writes. -/
lemma runtimeInto_callerFrame (modulus : CInputRef root (.unsignedWord sourceWidth))
    (refs : Refs root topCtx inner N additionalMembers) (before : Store inner)
    {shape : CShape} (other : CInputRef inner shape) (avoids : CallerFrameAvoids refs other) :
    (runtimeStep (model := model) modulus refs before).1.read other =
      before.read other := by
  rw [runtimeStep, Circuit.sequenceStoreRecord_store]
  exact (LatticeBatchRecoveryEndpoint.runtimeInto_callerFrame
    (liveModulus refs modulus) (endpointRefs refs) _ other avoids.endpoint).trans
    (LatticeSharedQuadraticInitialization.runtimeInto_callerFrame
      (liveModulus refs modulus) (initializationRefs refs) before other avoids.initialization)

/-- At the represented modulus the whole actual body returns the exact original store. -/
lemma runtimeStep_store_agrees (input : Input N)
    (modulus : CInputRef root (.unsignedWord sourceWidth))
    (refs : Refs root topCtx inner N additionalMembers) (separation : Separation refs)
    (before : Store inner) (stored : (before.read (liveModulus refs modulus)).toNat = N) :
    (runtimeStep (model := model) modulus refs before).1 =
      (step (model := model) input refs before).1 := by
  have separate := LatticeBatchRecoveryWorkspaceViews.initializationSeparation
    refs.topTransport refs.pairTransport refs.cells separation.cells refs.parameter
  have fresh := initializationCallerFrame_of_rootInput refs separation modulus
  have agreement := LatticeSharedQuadraticInitialization.runtimeStep_store_agrees
    (model := model) input (liveModulus refs modulus) (initializationRefs refs)
    separate before stored (fresh.setup .generator)
  let initialized :=
    (LatticeSharedQuadraticInitialization.step (model := model) input
      (initializationRefs refs) before).1
  have retained : (initialized.read (liveModulus refs modulus)).toNat = N :=
    (congrArg CShape.Value.toNat
      (LatticeSharedQuadraticInitialization.into_callerFrame (model := model) input
        (initializationRefs refs) before (liveModulus refs modulus) fresh)).trans stored
  have free : LatticeBatchRecoveryTail.CallerFrameAvoids (endpointRefs refs).tail
      (liveModulus refs modulus) :=
    ⟨seedCallerFrame refs separation modulus, fun _ => pairCallerFrame refs separation modulus _ _⟩
  rw [runtimeStep, Circuit.sequenceStoreRecord_store, step_store, agreement]
  exact LatticeBatchRecoveryEndpoint.runtimeStep_store_agrees input (liveModulus refs modulus)
    (endpointRefs refs) (endpointSeparation refs separation) initialized free retained

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeBatchRecoveryWorkspaceBody
