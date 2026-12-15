/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Counts.Checks
import all QuantumAlg.Components.Classical.FirstAccepted.Resources

/-! # Exact original service counts on an actual scoped recovery attempt -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalRoutines OrderRecovery.Native

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {ctx : RuntimeCtx .quantum}

local notation "m" => geometry.model G
local notation "t" => geometry.phaseWidth

private lemma recoverSample_count_le (inputs : Inputs geometry G ctx)
    (sample : CInputRef ctx (sampleShape geometry)) (selection : FirstAccepted.Refs ctx t)
    (event : Resource.Event m) (outside : ∀ coordinate, .classicalOperation coordinate ≠ event)
    (path : (recoverSample inputs sample selection).Path) :
    ResourcePool.count event ((recoverSample inputs sample selection).resourcePool path) ≤
      ResourcePool.count event (ResourcePool.singleton (.classicalQuery (model := m) .reset) +
        t • ResourcePool.singleton (.classicalQuery (model := m) .groupOperation) 2 +
        ResourcePool.singleton (.classicalQuery (model := m) .equalityTest)) := by
  unfold recoverSample
  refine scoped_count_le (model := m) _ _ event _ ?_ path
  intro inner cells distinct transport separated selected
  let refs := attemptRefs cells
  let lifted := liftInputs inputs transport
  let verify := recoverSampleChecks lifted (transport.liftInput sample) refs
  let chooseInputs : FirstAccepted.Inputs inner t :=
    ⟨.storage refs.acceptedCandidate.toCStorageRef, .storage refs.candidate.toCStorageRef⟩
  let step := FirstAccepted.circuit (model := m) chooseInputs (liftSelector selection transport)
  refine (Circuit.resourcePool_count_seq verify step event selected).le.trans ?_
  have acceptedBound := ResourcePool.le_iff_count.mp
    (FirstAccepted.firstAccepted_pool_le chooseInputs (liftSelector selection transport)
      selected.2) event
  have accepted : ResourcePool.count event (step.resourcePool selected.2) = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine acceptedBound.trans_eq ?_
    rw [FirstAccepted.nativeEnvelope, ← ResourcePool.ofList_append, ResourcePool.count_ofList]
    apply List.count_eq_zero_of_not_mem
    intro present
    simp only [FirstAccepted.decisionEvents, FirstAccepted.copyEvents, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with same | same | same | same <;> exact outside _ same.symm
  rw [accepted, Nat.add_zero]
  exact recoverChecks_count_le lifted (transport.liftInput sample) refs event outside selected.1

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
