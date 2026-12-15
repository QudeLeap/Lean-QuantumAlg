/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Original.Readiness
import all QuantumAlg.Core.Execution.Basis.Seeded.Processing
import all QuantumAlg.Core.Execution.State.Support

/-! # Full supported sampling histories preserve the admitted order, count and seed -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {ctx : RuntimeCtx .quantum}
    {countWidth N count : Nat}
    (order : CInputRef ctx (.unsignedWord (geometry.orderWidth + 1)))
    (reads : RetryReads ctx countWidth)
    (environment : (geometry.model G).Environment)

local notation "m" => Geometry.model geometry G

private lemma samplingReady_mapHistory {Reference : Register} {H K : Type}
    [Fintype H] [Fintype K] (state : State ctx Reference H)
    (tag : H → K) (seed : BasisSeeded.Holds ctx.quantumLayout.zeroLabel state) :
    BasisSeeded.Holds ctx.quantumLayout.zeroLabel (state.mapHistory tag) := by
  unfold State.mapHistory
  exact BasisSeeded.mapStore ctx.quantumLayout.zeroLabel state seed id
    (fun row => tag row.2)

private lemma ready_map_history {Reference : Register} {H K : Type} [Fintype H] [Fintype K]
    (state : State ctx Reference ((m).HiddenState × H))
    (tag : (m).HiddenState × H → (m).HiddenState × K)
    (ready : SamplingReadyN (G := G) (geometry := geometry) order N reads count state) :
    SamplingReadyN (G := G) (geometry := geometry) order N reads count
      (state.mapHistory tag) := by
  exact ⟨State.supported_store_mapHistory state tag
    (fun store => (store.read reads.count).toNat = count) ready.countValue,
    State.supported_store_mapHistory state tag
      (fun store => (store.read order).toNat = N) ready.orderValue,
    samplingReady_mapHistory state tag ready.zeroBank⟩

/-- The entire real selected prefix retains every invariant of each actually selected slot. -/
lemma selectedSampling_keepsReady (capacity : Nat) (labels : Fin capacity → Nat)
    (round : Fin capacity → Circuit m ctx ctx)
    (perSlot : ∀ slot (Reference : Register) {H : Type} [Fintype H]
      (state : State ctx Reference ((m).HiddenState × H)),
      SamplingReadyN (G := G) (geometry := geometry) order N reads count state →
      SamplingReadyN (G := G) (geometry := geometry) order N reads count
        ((selectedSlot reads (labels slot) (round slot)).execute environment Reference state))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference ((m).HiddenState × History))
    (ready : SamplingReadyN (G := G) (geometry := geometry) order N reads count state) :
    SamplingReadyN (G := G) (geometry := geometry) order N reads count
      ((selectedSampling reads capacity labels round).execute environment Reference state) := by
  induction capacity generalizing History with
  | zero =>
    change SamplingReadyN (G := G) (geometry := geometry) order N reads count
      ((Circuit.id (model := m) (allowAllocation := true) ctx).execute environment
        Reference state)
    rw [Circuit.execute_id]
    let tag := fun old : (m).HiddenState × History => (old.1, (old.2, ()))
    have actual := ready_map_history order reads state tag ready
    have mapped : state.mapHistory tag =
        state.mapClassical (fun row => (row.1, (row.2.1, (row.2.2, ())))) := by
      unfold State.mapHistory
      exact ExecutionState.executionState_mapClassical_congr _ rfl
    exact mapped ▸ actual
  | succ capacity ih =>
    let head := selectedSlot reads (labels 0) (round 0)
    let tail := selectedSampling reads capacity (fun index => labels index.succ)
      (fun index => round index.succ)
    let next := head.execute environment Reference state
    have installed := perSlot 0 Reference state ready
    have retained := ih (fun index => labels index.succ) (fun index => round index.succ)
      (fun index => perSlot index.succ) next installed
    change SamplingReadyN (G := G) (geometry := geometry) order N reads count
      ((head.seq tail).execute environment Reference state)
    rw [Circuit.execute_seq]
    exact ready_map_history order reads _ _ retained

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
