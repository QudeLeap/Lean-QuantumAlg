/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Counts.Attempt
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Counts

/-! # Complete actual recovery emits no quantum coordinate on any returned path -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalRoutines OrderRecovery.Native

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {ctx : RuntimeCtx .quantum}

local notation "m" => geometry.model G
local notation "t" => geometry.phaseWidth

/-- Original quantum queried operations and gates never occur in the paid recovery code. -/
lemma recover_nonclassical_count_zero {countWidth : Nat} (inputs : Inputs geometry G ctx)
    (reads : RetryReads ctx countWidth) (capacity : Nat)
    (samples : Fin capacity → CInputRef ctx (sampleShape geometry))
    (output : CWriteRef ctx (.option (.unsignedWord t)))
    (event : Resource.Event m) (outside : ∀ coordinate, .classicalOperation coordinate ≠ event)
    (noService : ∀ coordinate, .classicalQuery coordinate ≠ event)
    (path : (recover inputs reads capacity samples output).Path) :
    ResourcePool.count event ((recover inputs reads capacity samples output).resourcePool
      path) = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold recover
  refine scoped_count_le (model := m) _ _ event 0 ?_ path
  intro inner cells distinct transport separated actual
  let selection := selectorRefs cells
  let round := fun slot : Fin capacity => recoverSample (liftInputs inputs transport)
    (transport.liftInput (samples slot)) selection
  let loop := selectedSampling (liftRetryReads reads transport) capacity Fin.val round
  let pack := selectionPack selection (transport.liftWrite output)
  refine (Circuit.resourcePool_count_seq loop (BitWord.instruction (execution := m) pack)
    event actual).le.trans ?_
  have packing := op_count_nonclassical event outside pack actual.2
  rw [packing, add_zero]
  have within (slot : Fin capacity) (path : (round slot).Path) :
      ResourcePool.count event ((round slot).resourcePool path) ≤ 0 := by
    have bound := recoverSample_count_le (liftInputs inputs transport)
      (transport.liftInput (samples slot)) selection event outside path
    refine bound.trans_eq ?_
    simp [ResourcePool.count_add, ResourcePool.count_nsmul, ResourcePool.count_singleton, noService]
  have used := selectedSampling_nonclassical_count_le (liftRetryReads reads transport)
    capacity Fin.val round event outside 0 within actual.1
  simpa only [Nat.mul_zero] using used

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
