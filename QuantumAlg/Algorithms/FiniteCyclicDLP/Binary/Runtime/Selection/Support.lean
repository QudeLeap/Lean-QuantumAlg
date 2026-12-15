/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.Switch.Bit
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Selection
import all QuantumAlg.Core.Execution.Classical.Composition.Control
import all QuantumAlg.Core.Execution.Circuit.Switch

/-! # Positive sampling records take the arm selected by the stored paid count -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind}

private lemma fixedBit_execution (input : CInputRef ctx .bit)
    (active idle : Circuit model ctx ctx) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) (choice : Bool)
    (fixed : ∀ entry, 0 < (state.block entry).mass → (entry.1.read input).toBool = choice) :
    (Circuit.ifBit input active idle).execute environment Reference state =
      Circuit.conditionalClassicalPart environment active idle choice state := by
  cases choice <;>
    exact Circuit.execute_ifBit_fixed input active idle environment Reference state _ fixed

variable [BitWord.Selected model] {countWidth : Nat}

/-- Every positive record after the actual comparison has the correct branch bit. -/
lemma selectSlot_positive_flag (reads : RetryReads ctx countWidth) (slot count : Nat)
    (fits : slot < 2 ^ countWidth)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History))
    (fixed : ∀ entry, 0 < (state.block entry).mass → (entry.1.read reads.count).toNat = count)
    (entry : Store ctx × (model.HiddenState ×
      (History × (selectSlot (model := model) reads slot).Path)))
    (positive : 0 < (((selectSlot (model := model) reads slot).execute environment Reference
      state).block entry).mass) :
    (entry.1.read (activeInput reads)).toBool = decide (slot < count) := by
  rw [selectSlot_actual] at positive
  obtain ⟨prior, output, priorPositive⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff state _ entry).mp positive
  have storeEq : (selectSlotRecord (model := model) reads slot prior.1).1 = entry.1 :=
    congrArg Prod.fst output
  rw [← storeEq, selectSlotRecord_active reads slot prior.1 fits, fixed prior priorPositive]
  rfl

omit [BitWord.Selected model] in
private lemma fixedBit_selected_arm (input : CInputRef ctx .bit)
    (active : Circuit model ctx ctx) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) (choice : Bool)
    (fixed : ∀ entry, 0 < (state.block entry).mass → (entry.1.read input).toBool = choice)
    (entry : Store ctx × (model.HiddenState × (History × (active.Path ⊕ Unit))))
    (positive : 0 < (((Circuit.ifBit input active (.id ctx)).execute environment Reference
      state).block entry).mass) :
    branchCount entry.2.2.2 = choice.toNat := by
  let idle := Circuit.id (model := model) (allowAllocation := true) ctx
  have selected := fixedBit_execution input active idle environment Reference state choice fixed
  rw [selected] at positive
  cases choice with
  | false =>
      let update (history : model.HiddenState × (History × Unit)) :
          model.HiddenState × (History × (active.Path ⊕ Unit)) :=
        (history.1, (history.2.1, Sum.inr history.2.2))
      let after := idle.execute environment Reference state
      change 0 < ((after.mapHistory update).block entry).mass at positive
      obtain ⟨_, path, _⟩ :=
        (Circuit.switch_mapHistory_positive after update entry).mp positive
      exact (congrArg (fun item => branchCount item.2.2.2) path).symm
  | true =>
      let update (history : model.HiddenState × (History × active.Path)) :
          model.HiddenState × (History × (active.Path ⊕ Unit)) :=
        (history.1, (history.2.1, Sum.inl history.2.2))
      let after := active.execute environment Reference state
      change 0 < ((after.mapHistory update).block entry).mass at positive
      obtain ⟨_, path, _⟩ :=
        (Circuit.switch_mapHistory_positive after update entry).mp positive
      exact (congrArg (fun item => branchCount item.2.2.2) path).symm

private def seqHistory {Hidden History First Second : Type}
    (history : Hidden × ((History × First) × Second)) :
    Hidden × (History × (First × Second)) :=
  (history.1, (history.2.1.1, (history.2.1.2, history.2.2)))

omit [BitWord.Selected model] in
private lemma sequentialPrefix_positive (first second : Circuit model ctx ctx)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History))
    (entry : Store ctx × (model.HiddenState × (History × (first.Path × second.Path))))
    (positive : 0 < (((first.seq second).execute environment Reference state).block
      entry).mass) :
    ∃ matched : Store ctx × (model.HiddenState × ((History × first.Path) × second.Path)),
      (matched.1, seqHistory matched.2) = entry ∧
        0 < ((second.execute environment Reference (first.execute environment Reference
          state)).block matched).mass := by
  rw [Circuit.execute_seq environment first second state] at positive
  let after := second.execute environment Reference (first.execute environment Reference state)
  exact (Circuit.switch_mapHistory_positive after seqHistory entry).mp positive

/-- The decoded active arm of a complete supported slot path uses the actual count. -/
lemma selectedSlot_positive_active (reads : RetryReads ctx countWidth) (slot count : Nat)
    (round : Circuit model ctx ctx) (fits : slot < 2 ^ countWidth)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History))
    (fixed : ∀ entry, 0 < (state.block entry).mass → (entry.1.read reads.count).toNat = count)
    (entry : Store ctx × (model.HiddenState × (History × (selectedSlot reads slot round).Path)))
    (positive : 0 < (((selectedSlot reads slot round).execute environment Reference
      state).block entry).mass) :
    branchCount entry.2.2.2.2 = if slot < count then 1 else 0 := by
  let select := selectSlot (model := model) reads slot
  let idle := Circuit.id (model := model) (allowAllocation := true) ctx
  let tail := Circuit.ifBit (activeInput reads) round idle
  obtain ⟨matched, same, positiveTail⟩ :=
    sequentialPrefix_positive select tail environment Reference state entry positive
  have samePath : matched.2.2.2 = entry.2.2.2.2 :=
    congrArg (fun item => item.2.2.2.2) same
  rw [← samePath]
  have arm := fixedBit_selected_arm (activeInput reads) round environment Reference
    (select.execute environment Reference state) (decide (slot < count))
    (fun item supported => selectSlot_positive_flag reads slot count fits environment Reference
      state fixed item supported) matched positiveTail
  exact arm.trans (by by_cases selected : slot < count <;> simp [selected, Bool.toNat])

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
