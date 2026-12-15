/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Pool.Checks

/-! # Independent native event budgets for paid finite-cyclic recovery -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalRoutines OrderRecovery.Native

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {ctx : RuntimeCtx .quantum}

local notation "native" => geometry.model G
local notation "n" => geometry.orderWidth
local notation "t" => geometry.phaseWidth

private def recoveryAttemptPool (geometry : Geometry) (G : Type u) [Group G] [Fintype G] :
    ResourcePool (geometry.model G) :=
  recoveryChecksPool geometry G + FirstAccepted.nativeEnvelope (geometry.model G)
    geometry.phaseWidth

private lemma recoverSample_pool_le (inputs : Inputs geometry G ctx)
    (sample : CInputRef ctx (sampleShape geometry)) (selection : FirstAccepted.Refs ctx t)
    (path : (recoverSample inputs sample selection).Path) :
    (recoverSample inputs sample selection).resourcePool path ≤ recoveryAttemptPool geometry G := by
  unfold recoverSample withCells
  refine withCellsFrom_pool_le (model := native) (Transport.id ctx) (attemptShapes t)
    (fun cells _ transport _ =>
      let refs := attemptRefs cells
      let reads : FirstAccepted.Inputs _ t :=
        ⟨.storage refs.acceptedCandidate.toCStorageRef, .storage refs.candidate.toCStorageRef⟩
      (recoverSampleChecks (liftInputs inputs transport) (transport.liftInput sample) refs).seq
        (FirstAccepted.circuit reads (liftSelector selection transport)))
    (recoveryAttemptPool geometry G) ?_ path
  intro inner cells distinct move separated chosen
  let refs := attemptRefs cells
  let checks := recoverSampleChecks (liftInputs inputs move) (move.liftInput sample) refs
  let reads : FirstAccepted.Inputs inner t :=
    ⟨.storage refs.acceptedCandidate.toCStorageRef, .storage refs.candidate.toCStorageRef⟩
  let selected := FirstAccepted.circuit (model := native) reads (liftSelector selection move)
  have checkBound : checks.resourcePool chosen.1 ≤ recoveryChecksPool geometry G :=
    recovery_checks_pool_le (liftInputs inputs move) (move.liftInput sample) refs chosen.1
  have selectionBound : selected.resourcePool chosen.2 ≤
      FirstAccepted.nativeEnvelope native t :=
    FirstAccepted.firstAccepted_pool_le (model := native) reads (liftSelector selection move)
      chosen.2
  exact seq_pool_le checks selected chosen checkBound selectionBound

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
