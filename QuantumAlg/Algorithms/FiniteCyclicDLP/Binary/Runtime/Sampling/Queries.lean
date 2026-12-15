/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.PathResources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.PathResources

/-! # Each physically selected slot adds exactly one original query to its actual trace -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

private lemma selectedSlot_count_eq {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {countWidth : Nat}
    (reads : RetryReads ctx countWidth) (slot : Nat) (round : Circuit model ctx ctx)
    (event : Resource.Event model) (quantum : ∀ coordinate, .classicalOperation coordinate ≠ event)
    (onePerRound : ∀ path, ResourcePool.count event (round.resourcePool path) = 1)
    (path : (selectedSlot reads slot round).Path) :
    ResourcePool.count event ((selectedSlot reads slot round).resourcePool path) =
      branchCount path.2 := by
  let selector := selectSlot (model := model) reads slot
  let idle := Circuit.id (model := model) (allowAllocation := true) ctx
  let arms := Circuit.ifBit (activeInput reads) round idle
  have charge := Circuit.resourcePool_count_seq selector arms event path
  have compare := selectSlot_count_zero_of_not_classical reads slot event quantum path.1
  change ResourcePool.count event ((selector.seq arms).resourcePool path) = _
  rw [charge]
  change ResourcePool.count event (selector.resourcePool path.1) +
    ResourcePool.count event (arms.resourcePool path.2) = _
  rw [compare, Nat.zero_add]
  generalize path.2 = choice
  cases choice with
  | inl active => exact onePerRound active
  | inr inactive => exact ResourcePool.count_zero event

/-- No slot selector or idle arm contributes an original physical query. -/
lemma selectedSampling_count_eq {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {countWidth : Nat}
    (reads : RetryReads ctx countWidth) (capacity : Nat)
    (labels : Fin capacity → Nat) (rounds : Fin capacity → Circuit model ctx ctx)
    (event : Resource.Event model) (quantum : ∀ coordinate, .classicalOperation coordinate ≠ event)
    (onePerRound : ∀ slot path, ResourcePool.count event ((rounds slot).resourcePool path) = 1)
    (path : (selectedSampling reads capacity labels rounds).Path) :
    ResourcePool.count event ((selectedSampling reads capacity labels rounds).resourcePool path) =
      selectedCount reads capacity labels rounds path := by
  induction capacity with
  | zero => exact ResourcePool.count_zero event
  | succ capacity ih =>
    let first := selectedSlot reads (labels 0) (rounds 0)
    let rest := selectedSampling reads capacity (fun index => labels index.succ)
      (fun index => rounds index.succ)
    have separate := Circuit.resourcePool_count_seq first rest event path
    have head := selectedSlot_count_eq reads (labels 0) (rounds 0) event quantum
      (onePerRound 0) path.1
    have tail := ih (fun index => labels index.succ) (fun index => rounds index.succ)
      (fun index => onePerRound index.succ) path.2
    exact separate.trans (congrArg₂ Nat.add head tail)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
