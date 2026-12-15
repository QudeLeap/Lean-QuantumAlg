/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.RetainedCount
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Resources
import all QuantumAlg.Core.Execution.Time

/-! # Native resources bound each actual supported child path of paid sampling -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind}

private lemma fixedBit_selected_source (input : CInputRef ctx .bit)
    (active : Circuit model ctx ctx) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (fixed : ∀ entry, 0 < (state.block entry).mass → (entry.1.read input).toBool = true)
    (entry : Store ctx × (model.HiddenState × (History × (active.Path ⊕ Unit))))
    (positive : 0 < (((Circuit.ifBit input active (.id ctx)).execute environment Reference
      state).block entry).mass) :
    ∃ source : Store ctx × (model.HiddenState × (History × active.Path)),
      Sum.inl source.2.2.2 = entry.2.2.2 ∧
        0 < ((active.execute environment Reference state).block source).mass := by
  let idle := Circuit.id (model := model) (allowAllocation := true) ctx
  rw [fixedBit_execution input active idle environment Reference state true fixed] at positive
  let tag (history : model.HiddenState × (History × active.Path)) :
      model.HiddenState × (History × (active.Path ⊕ Unit)) :=
    (history.1, (history.2.1, Sum.inl history.2.2))
  let after := active.execute environment Reference state
  change 0 < ((after.mapHistory tag).block entry).mass at positive
  obtain ⟨source, row, live⟩ := (Circuit.switch_mapHistory_positive after tag entry).mp positive
  exact ⟨source, congrArg (fun item => item.2.2.2) row, live⟩

private structure PathCharge where
  use : (code : Circuit model ctx ctx) → code.Path → Nat
  seq (first second : Circuit model ctx ctx) (path : (first.seq second).Path) :
    use (first.seq second) path = use first path.1 + use second path.2
  id (path : (Circuit.id (model := model) (allowAllocation := true) ctx).Path) :
    use (Circuit.id ctx) path = 0
  trueArm (input : CInputRef ctx .bit) (first second : Circuit model ctx ctx)
      (path : first.Path) :
    use (.ifBit input first second) (.inl path) = use first path
  falseArm (input : CInputRef ctx .bit) (first second : Circuit model ctx ctx)
      (path : second.Path) :
    use (.ifBit input first second) (.inr path) = use second path

variable [BitWord.Selected model] {countWidth : Nat}
    (reads : RetryReads ctx countWidth) (environment : model.Environment)
    (charge : PathCharge (model := model) (ctx := ctx)) (perRound : Nat)

variable (Ready : ∀ {Reference : Register} {History : Type} [Fintype History],
    State ctx Reference (model.HiddenState × History) → Prop)

private def SupportedCharge (round : Circuit model ctx ctx) : Prop :=
  ∀ (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) (count : Nat),
    fixedCount reads state count → Ready state →
    ∀ entry, 0 < ((round.execute environment Reference state).block entry).mass →
      charge.use round entry.2.2.2 ≤ perRound

private lemma selectedSlot_supported_charge_le (slot count : Nat) (fits : slot < 2 ^ countWidth)
    (round : Circuit model ctx ctx) (bounded : SupportedCharge reads environment charge perRound
      Ready round)
    (selectZero : ∀ path, charge.use (selectSlot (model := model) reads slot) path = 0)
    (selectReady : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (model.HiddenState × History)), Ready state →
        Ready ((selectSlot (model := model) reads slot).execute environment Reference state))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (fixed : fixedCount reads state count) (ready : Ready state)
    (entry : Store ctx × (model.HiddenState × (History × (selectedSlot reads slot round).Path)))
    (positive : 0 < (((selectedSlot reads slot round).execute environment Reference
      state).block entry).mass) :
    charge.use (selectedSlot reads slot round) entry.2.2.2 ≤
      branchCount entry.2.2.2.2 * perRound := by
  let comparison := selectSlot (model := model) reads slot
  let idle := Circuit.id (model := model) (allowAllocation := true) ctx
  let arm := Circuit.ifBit (activeInput reads) round idle
  let path := entry.2.2.2
  have divided := charge.seq comparison arm path
  rw [selectZero, Nat.zero_add] at divided
  refine divided.le.trans ?_
  by_cases active : slot < count
  · obtain ⟨mid, row, live⟩ :=
      sequentialPrefix_positive comparison arm environment Reference state entry positive
    have flag := fun item : Store ctx × (model.HiddenState × (History × comparison.Path)) =>
      fun live => (selectSlot_positive_flag reads slot count fits environment
        Reference state fixed item live).trans (decide_eq_true active)
    have compared := selectSlot_fixedCount reads environment slot count Reference state fixed
    obtain ⟨source, branch, branchLive⟩ := fixedBit_selected_source (activeInput reads) round
      environment Reference (comparison.execute environment Reference state) flag mid live
    have selected : Sum.inl source.2.2.2 = path.2 :=
      branch.trans (congrArg (fun item => item.2.2.2.2) row)
    change charge.use arm path.2 ≤ branchCount path.2 * perRound
    rw [← selected, charge.trueArm]
    simpa only [branchCount, Nat.one_mul] using bounded Reference _ count compared
      (selectReady Reference state ready) source branchLive
  · have chosen := selectedSlot_positive_active reads slot count round fits environment
      Reference state fixed entry positive
    have off : branchCount path.2 = 0 := by simpa only [ite_eq_right active] using chosen
    have idlePath : path.2 = Sum.inr () := by
      cases h : path.2 with
      | inl actual =>
        rw [h] at off
        exact (Nat.one_ne_zero off).elim
      | inr actual => cases actual; rfl
    change charge.use arm path.2 ≤ branchCount path.2 * perRound
    rw [idlePath, charge.falseArm, charge.id]
    exact Nat.zero_le _

private lemma selectedSampling_supported_charge_le
    (capacity count : Nat) (slotLabel : Fin capacity → Nat) (round : Fin capacity →
      Circuit model ctx ctx)
    (fits : ∀ slot, slotLabel slot < 2 ^ countWidth)
    (selectZero : ∀ slot path, charge.use (selectSlot (model := model)
      reads (slotLabel slot)) path = 0)
    (selectReady : ∀ slot (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (model.HiddenState × History)), Ready state →
        Ready ((selectSlot (model := model) reads (slotLabel slot)).execute
          environment Reference state))
    (slotReady : ∀ slot (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (model.HiddenState × History)),
      fixedCount reads state count → Ready state →
      let next := (selectedSlot reads (slotLabel slot) (round slot)).execute
        environment Reference state
      fixedCount reads next count ∧ Ready next)
    (roundBounds : ∀ slot, SupportedCharge reads environment charge perRound Ready (round slot))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (fixed : fixedCount reads state count) (ready : Ready state)
    (entry : Store ctx × (model.HiddenState ×
      (History × (selectedSampling reads capacity slotLabel round).Path)))
    (positive : 0 < (((selectedSampling reads capacity slotLabel round).execute environment
      Reference state).block entry).mass) :
    charge.use (selectedSampling reads capacity slotLabel round) entry.2.2.2 ≤
      selectedCount reads capacity slotLabel round entry.2.2.2 * perRound := by
  induction capacity generalizing History with
  | zero =>
    exact (charge.id _).le.trans (Nat.zero_le _)
  | succ capacity ih =>
    let head := selectedSlot reads (slotLabel 0) (round 0)
    let tail := selectedSampling reads capacity (fun index => slotLabel index.succ)
      (fun index => round index.succ)
    let middle := head.execute environment Reference state
    obtain ⟨before, output, beforeLive⟩ :=
      sequentialPrefix_positive head tail environment Reference state entry positive
    obtain ⟨earlier, history, earlierLive⟩ :=
      positiveEarlierHistory tail environment Reference middle before beforeLive
    have headPath : earlier.2.2.2 = entry.2.2.2.1 :=
      (congrArg Prod.snd history).trans (congrArg (fun row => row.2.2.2.1) output)
    have tailPath : before.2.2.2 = entry.2.2.2.2 :=
      congrArg (fun row => row.2.2.2.2) output
    have first := selectedSlot_supported_charge_le reads environment charge perRound Ready
      (slotLabel 0) count (fits 0) (round 0) (roundBounds 0) (selectZero 0)
      (selectReady 0) Reference state fixed ready earlier earlierLive
    have retained := slotReady 0 Reference state fixed ready
    have rest := ih (fun index => slotLabel index.succ) (fun index => round index.succ)
      (fun index => fits index.succ)
      (fun index => selectZero index.succ) (fun index => selectReady index.succ)
      (fun index => slotReady index.succ) (fun index => roundBounds index.succ)
      middle retained.1 retained.2
      before beforeLive
    rw [headPath] at first
    rw [tailPath] at rest
    refine (charge.seq head tail entry.2.2.2).le.trans ?_
    exact (Nat.add_le_add first rest).trans (Nat.add_mul _ _ perRound).symm.le

private def countCharge (event : Resource.Event model) : PathCharge (model := model)
    (ctx := ctx) where
  use code path := ResourcePool.count event (code.resourcePool path)
  seq first second path := Circuit.resourcePool_count_seq first second event path
  id _ := ResourcePool.count_zero event
  trueArm _ _ _ _ := rfl
  falseArm _ _ _ _ := rfl

private def timeCharge : PathCharge (model := model) (ctx := ctx) where
  use := Circuit.quantumTime
  seq first second path := Circuit.quantumTime_seq first second path.1 path.2
  id := Circuit.quantumTime_id ctx
  trueArm _ _ _ _ := rfl
  falseArm _ _ _ _ := rfl

variable (capacity : Nat) (slotLabel : Fin capacity → Nat)
    (round : Fin capacity → Circuit model ctx ctx)

/-- Every positive record pays event counts only for its actually selected rounds. -/
lemma selectedSampling_supported_count_le (count : Nat) (event : Resource.Event model)
    (selectZero : ∀ slot path, ResourcePool.count event ((selectSlot (model := model)
      reads (slotLabel slot)).resourcePool path) = 0)
    (selectReady : ∀ slot (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (model.HiddenState × History)), Ready state →
        Ready ((selectSlot (model := model) reads (slotLabel slot)).execute
          environment Reference state))
    (slotReady : ∀ slot (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (model.HiddenState × History)),
      fixedCount reads state count → Ready state →
      let next := (selectedSlot reads (slotLabel slot) (round slot)).execute
        environment Reference state
      fixedCount reads next count ∧ Ready next)
    (roundBounds : ∀ slot,
      SupportedCharge reads environment (countCharge event) perRound Ready (round slot))
    (fits : ∀ slot, slotLabel slot < 2 ^ countWidth)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (fixed : fixedCount reads state count) (ready : Ready state)
    (entry : Store ctx × (model.HiddenState ×
      (History × (selectedSampling reads capacity slotLabel round).Path)))
    (positive : 0 < (((selectedSampling reads capacity slotLabel round).execute environment
      Reference state).block entry).mass) :
    ResourcePool.count event ((selectedSampling reads capacity slotLabel round).resourcePool
      entry.2.2.2) ≤
      selectedCount reads capacity slotLabel round entry.2.2.2 * perRound :=
  selectedSampling_supported_charge_le reads environment (countCharge event) perRound Ready
    capacity count slotLabel round fits selectZero selectReady slotReady roundBounds
    Reference state fixed ready entry positive

/-- The complete quantum dependency time adds only the times of actual selected rounds. -/
lemma selectedSampling_supported_time_le (count : Nat)
    (selectZero : ∀ slot path, (selectSlot (model := model) reads
      (slotLabel slot)).quantumTime path = 0)
    (selectReady : ∀ slot (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (model.HiddenState × History)), Ready state →
        Ready ((selectSlot (model := model) reads (slotLabel slot)).execute
          environment Reference state))
    (slotReady : ∀ slot (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (model.HiddenState × History)),
      fixedCount reads state count → Ready state →
      let next := (selectedSlot reads (slotLabel slot) (round slot)).execute
        environment Reference state
      fixedCount reads next count ∧ Ready next)
    (roundBounds : ∀ slot, SupportedCharge reads environment timeCharge perRound Ready (round slot))
    (fits : ∀ slot, slotLabel slot < 2 ^ countWidth)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (fixed : fixedCount reads state count) (ready : Ready state)
    (entry : Store ctx × (model.HiddenState ×
      (History × (selectedSampling reads capacity slotLabel round).Path)))
    (positive : 0 < (((selectedSampling reads capacity slotLabel round).execute environment
      Reference state).block entry).mass) :
    (selectedSampling reads capacity slotLabel round).quantumTime entry.2.2.2 ≤
      selectedCount reads capacity slotLabel round entry.2.2.2 * perRound :=
  selectedSampling_supported_charge_le reads environment timeCharge perRound Ready
    capacity count slotLabel round fits selectZero selectReady slotReady roundBounds
    Reference state fixed ready entry positive

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
