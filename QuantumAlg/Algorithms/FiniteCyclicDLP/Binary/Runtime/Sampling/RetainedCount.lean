/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Support
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Selection.Support
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Observation

/-! # The real selection comparison and idle arm preserve the paid count -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind} {countWidth : Nat}
    (reads : RetryReads ctx countWidth) (environment : model.Environment)

variable [BitWord.Selected model]

private lemma selectSlot_fixedCount (slot count : Nat) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History))
    (live : fixedCount reads state count) :
    fixedCount reads ((selectSlot (model := model) reads slot).execute environment Reference state)
      count := by
  intro entry positive
  rw [selectSlot_actual] at positive
  obtain ⟨source, placed, supported⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff state _ entry).mp positive
  have poststore := congrArg Prod.fst placed
  change (selectSlotRecord (model := model) reads slot source.1).1 = entry.1 at poststore
  rw [← poststore, selectSlotRecord_count, live source supported]

/-- A complete live comparison and conditional round preserve its own paid count. -/
lemma selectedSlot_retainsCount (slot : Nat) (round : Circuit model ctx ctx)
    (fits : slot < 2 ^ countWidth)
    (kept : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (model.HiddenState × History)) (count : Nat),
      fixedCount reads state count → fixedCount reads (round.execute environment Reference state)
        count) :
    SlotRetainsCount reads slot round environment := by
  intro Reference History finite state count live
  let read (store : Store ctx) := store.read reads.count
  let accepted (value : CShape.Value (.unsignedWord countWidth)) := value.toNat = count
  let comparison := selectSlot (model := model) reads slot
  let compared := comparison.execute environment Reference state
  let selected := selectedSlot reads slot round
  have still : fixedCount reads compared count :=
    selectSlot_fixedCount reads environment slot count Reference state live
  change ∀ entry, 0 < ((selected.execute environment Reference state).block entry).mass →
    accepted (read entry.1)
  apply (observeStore_supported (selected.execute environment Reference state) read accepted).mp
  by_cases active : slot < count
  · have same := selectedSlot_active_observation reads slot count round environment Reference
      state read fits live active
    rw [same]
    exact (observeStore_supported (round.execute environment Reference compared) read
      accepted).mpr (kept Reference compared count still)
  · have same := selectedSlot_idle_observation reads slot count round environment Reference
      state read fits live (Nat.le_of_not_gt active)
    rw [same]
    exact (observeStore_supported compared read accepted).mpr still

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
