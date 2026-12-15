/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Selection.Support
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.Circuit.History.Selection
import all QuantumAlg.Core.Execution.Circuit.Switch

/-! # Complete supported sampling paths retain exactly the selected prefix -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

open scoped BigOperators

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {countWidth : Nat}

private def fixedCount (reads : RetryReads ctx countWidth) {Reference : Register}
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History))
    (count : Nat) : Prop :=
  ∀ entry, 0 < (state.block entry).mass → (entry.1.read reads.count).toNat = count

/-- Preserving the actual count across one slot is a per-store invariant for this runtime. -/
def SlotRetainsCount (reads : RetryReads ctx countWidth) (slot : Nat)
    (round : Circuit model ctx ctx) (environment : model.Environment) : Prop :=
  ∀ (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) (count : Nat),
    fixedCount reads state count →
      fixedCount reads ((selectedSlot reads slot round).execute environment Reference state) count

omit [BitWord.Selected model] in
private lemma positiveEarlierHistory {pre post : RuntimeCtx model.kind}
    (code : Circuit model pre post)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History] (state : State pre Reference (model.HiddenState × History))
    (entry : Store post × (model.HiddenState × (History × code.Path)))
    (positive : 0 < ((code.execute environment Reference state).block entry).mass) :
    ∃ old : Store pre × (model.HiddenState × History),
      old.2.2 = entry.2.2.1 ∧ 0 < (state.block old).mass := by
  let history := entry.2.2.1
  by_contra noPredecessor
  have empty : state.selectHistory (fun record => id record.2) history = ExecutionState.zero := by
    apply ExecutionState.ext
    intro old
    by_cases same : old.2.2 = history
    · have zero := state.block_eq_zero_of_mass_eq_zero old
        (le_antisymm (le_of_not_gt (fun supported => noPredecessor ⟨old, same, supported⟩))
          (state.block old).mass_nonneg)
      simp only [State.selectHistory, ExecutionState.selectClassical_block, id_eq, same, ite_true,
        zero, ExecutionState.zero_block]
    · simp only [State.selectHistory, ExecutionState.selectClassical_block, id_eq, same, ite_false,
        ExecutionState.zero_block]
  have follows := Circuit.execute_selectHistory code environment Reference state id history
  have retained : 0 < (((code.execute environment Reference state).selectHistory
      (fun record => id record.2.1) history).block entry).mass := by
    simpa only [State.selectHistory, ExecutionState.selectClassical_block, id_eq, history,
      ite_true] using positive
  rw [follows, empty, Circuit.switch_execute_zero, ExecutionState.zero_block,
    DensityOperator.zero_mass] at retained
  exact (lt_irrefl 0) retained

/-- A supported whole history visits exactly the active slots read from the same immutable count. -/
lemma selectedSampling_count_of_positive
    (reads : RetryReads ctx countWidth) (capacity count : Nat)
    (slotLabel : Fin capacity → Nat) (round : Fin capacity → Circuit model ctx ctx)
    (fits : ∀ index, slotLabel index < 2 ^ countWidth)
    (environment : model.Environment)
    (Ready : ∀ {Ref : Register} {H : Type} [Fintype H],
      State ctx Ref (model.HiddenState × H) → Prop)
    (retains : ∀ index (Ref : Register) {H : Type} [Fintype H]
      (state : State ctx Ref (model.HiddenState × H)),
      fixedCount reads state count → Ready state →
      let next := (selectedSlot reads (slotLabel index) (round index)).execute
        environment Ref state
      fixedCount reads next count ∧ Ready next)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (fixed : fixedCount reads state count) (ready : Ready state)
    (entry : Store ctx × (model.HiddenState ×
      (History × (selectedSampling reads capacity slotLabel round).Path)))
    (positive : 0 < (((selectedSampling reads capacity slotLabel round).execute environment
      Reference state).block entry).mass) :
    selectedCount reads capacity slotLabel round entry.2.2.2 =
      ∑ index : Fin capacity, if slotLabel index < count then 1 else 0 := by
  induction capacity generalizing History with
  | zero => simp [selectedCount]
  | succ capacity ih =>
    let head := selectedSlot reads (slotLabel 0) (round 0)
    let tail := selectedSampling reads capacity (fun index => slotLabel index.succ)
      (fun index => round index.succ)
    let middle := head.execute environment Reference state
    obtain ⟨before, output, beforePositive⟩ :=
      sequentialPrefix_positive head tail environment Reference state entry positive
    obtain ⟨earlier, earlierHistory, earlierPositive⟩ :=
      positiveEarlierHistory tail environment Reference middle before beforePositive
    have headPath :
        earlier.2.2.2 = entry.2.2.2.1 :=
      (congrArg Prod.snd earlierHistory).trans
        (congrArg (fun result => result.2.2.2.1) output)
    have tailPath : before.2.2.2 = entry.2.2.2.2 :=
      congrArg (fun result => result.2.2.2.2) output
    have headCount := selectedSlot_positive_active reads (slotLabel 0) count (round 0)
      (fits 0) environment Reference state fixed earlier earlierPositive
    have retained := retains 0 Reference state fixed ready
    have tailCount := ih (fun index => slotLabel index.succ) (fun index => round index.succ)
      (fun index => fits index.succ) (fun index => retains index.succ) middle
      retained.1 retained.2 before beforePositive
    rw [selectedCount, Fin.sum_univ_succ, ← headPath, ← tailPath]
    exact congrArg₂ Nat.add headCount tailCount

private lemma count_initialSegment (capacity count : Nat) (within : count ≤ capacity) :
    (∑ index : Fin capacity, if index.val < count then 1 else 0) = count := by
  induction capacity generalizing count with
  | zero =>
    have empty : count = 0 := by omega
    simp [empty]
  | succ capacity ih =>
    cases count with
    | zero => simp
    | succ count =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.zero_lt_succ, ite_true, Fin.val_succ, Nat.succ_lt_succ_iff]
      rw [ih count (Nat.le_of_succ_le_succ within), Nat.add_comm]

/-- The exact number of selected rounds on a supported path is the paid count. -/
lemma selectedSampling_prefix_count (reads : RetryReads ctx countWidth) (capacity count : Nat)
    (round : Fin capacity → Circuit model ctx ctx)
    (fits : capacity ≤ 2 ^ countWidth) (within : count ≤ capacity)
    (environment : model.Environment)
    (Ready : ∀ {Ref : Register} {H : Type} [Fintype H],
      State ctx Ref (model.HiddenState × H) → Prop)
    (retains : ∀ index (Ref : Register) {H : Type} [Fintype H]
      (state : State ctx Ref (model.HiddenState × H)),
      fixedCount reads state count → Ready state →
      let next := (selectedSlot reads (Fin.val index) (round index)).execute environment Ref state
      fixedCount reads next count ∧ Ready next)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (fixed : fixedCount reads state count) (ready : Ready state)
    (entry : Store ctx × (model.HiddenState ×
      (History × (selectedSampling reads capacity Fin.val round).Path)))
    (positive : 0 < (((selectedSampling reads capacity Fin.val round).execute environment
      Reference state).block entry).mass) :
    selectedCount reads capacity Fin.val round entry.2.2.2 = count :=
  (selectedSampling_count_of_positive reads capacity count Fin.val round
    (fun index => index.isLt.trans_le fits) environment Ready retains Reference state fixed ready
    entry positive).trans (count_initialSegment capacity count within)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
