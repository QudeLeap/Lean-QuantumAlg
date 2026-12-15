/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Selection.Support
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Support
import all QuantumAlg.Core.Execution.Classical.Composition.Control

/-! # Observations of the actual selected slot retain its paid comparison and true child -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

private def observeStore {kind : ProblemKind} {ctx : RuntimeCtx kind} {Reference : Register}
    {History Value : Type} [Fintype History] [Fintype Value]
    (state : State ctx Reference History) (read : Store ctx → Value) :
    ExecutionState Value (ctx.register.prod Reference) :=
  state.mapClassical (fun entry => read entry.1)

private lemma observeStore_supported {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference : Register} {History Value : Type} [Fintype History] [Fintype Value]
    (state : State ctx Reference History) (read : Store ctx → Value) (accepted : Value → Prop) :
    (∀ value, 0 < ((observeStore state read).block value).mass → accepted value) ↔
      ∀ row, 0 < (state.block row).mass → accepted (read row.1) := by
  constructor
  · intro values row supported
    apply values
    exact (ExecutionState.mapClassical_block_mass_pos_iff state (fun entry => read entry.1)
      (read row.1)).mpr ⟨row, rfl, supported⟩
  · intro rows value supported
    obtain ⟨row, readback, live⟩ :=
      (ExecutionState.mapClassical_block_mass_pos_iff state (fun entry => read entry.1)
        value).mp supported
    exact (congrArg accepted readback).mp (rows row live)

private lemma observeStore_mapHistory {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference : Register} {History Later Value : Type} [Fintype History] [Fintype Later]
    [Fintype Value] (state : State ctx Reference History) (relabel : History → Later)
    (read : Store ctx → Value) :
    observeStore (state.mapHistory relabel) read = observeStore state read := by
  unfold observeStore State.mapHistory
  rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

private lemma observeStore_seq {model : ExecutionModel} {pre mid post : RuntimeCtx model.kind}
    (first : Circuit model pre mid) (second : Circuit model mid post)
    (environment : model.Environment)
    (Reference : Register) {History Value : Type} [Fintype History] [Fintype Value]
    (state : State pre Reference (model.HiddenState × History)) (read : Store post → Value) :
    observeStore ((first.seq second).execute environment Reference state) read =
      observeStore (second.execute environment Reference
        (first.execute environment Reference state)) read := by
  rw [Circuit.execute_seq]
  exact observeStore_mapHistory _ _ read

private lemma observeStore_id {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (environment : model.Environment) (Reference : Register)
    {History Value : Type} [Fintype History] [Fintype Value]
    (state : State ctx Reference (model.HiddenState × History)) (read : Store ctx → Value) :
    observeStore ((Circuit.id (model := model) (allowAllocation := true) ctx).execute
      environment Reference state) read = observeStore state read := by
  rw [Circuit.execute_id]
  unfold observeStore
  rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

private lemma observeStore_conditional {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (hit miss : Circuit model ctx ctx) (environment : model.Environment)
    (Reference : Register) {History Value : Type} [Fintype History] [Fintype Value]
    (choice : Bool) (state : State ctx Reference (model.HiddenState × History))
    (read : Store ctx → Value) :
    observeStore (Circuit.conditionalClassicalPart environment hit miss choice state) read =
      if choice then observeStore (hit.execute environment Reference state) read
      else observeStore (miss.execute environment Reference state) read := by
  cases choice
  · let relabel (history : model.HiddenState × (History × miss.Path)) :
        model.HiddenState × (History × (hit.Path ⊕ miss.Path)) :=
      (history.1, (history.2.1, Sum.inr history.2.2))
    change observeStore ((miss.execute environment Reference state).mapHistory relabel) read = _
    exact observeStore_mapHistory (miss.execute environment Reference state) relabel read
  · let relabel (history : model.HiddenState × (History × hit.Path)) :
        model.HiddenState × (History × (hit.Path ⊕ miss.Path)) :=
      (history.1, (history.2.1, Sum.inl history.2.2))
    change observeStore ((hit.execute environment Reference state).mapHistory relabel) read = _
    exact observeStore_mapHistory (hit.execute environment Reference state) relabel read

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {countWidth : Nat} (reads : RetryReads ctx countWidth) (slot count : Nat)
    (round : Circuit model ctx ctx) (environment : model.Environment)
    (Reference : Register) {History Value : Type} [Fintype History] [Fintype Value]
    (state : State ctx Reference (model.HiddenState × History)) (read : Store ctx → Value)

private lemma selectedSlot_observation {chosen : Bool} (fits : slot < 2 ^ countWidth)
    (fixed : fixedCount reads state count) (which : decide (slot < count) = chosen) :
    let comparison := selectSlot (model := model) reads slot
    let idle := Circuit.id (model := model) (allowAllocation := true) ctx
    let compared := comparison.execute environment Reference state
    observeStore ((selectedSlot reads slot round).execute environment Reference state) read =
      observeStore (Circuit.conditionalClassicalPart environment round idle chosen compared) read :=
  by
    let compare := selectSlot (model := model) reads slot
    let idle := Circuit.id (model := model) (allowAllocation := true) ctx
    let arms := Circuit.ifBit (activeInput reads) round idle
    have fixedBit := fixedBit_execution (activeInput reads) round idle environment Reference
      (compare.execute environment Reference state) chosen
      (fun entry positive => (selectSlot_positive_flag reads slot count fits environment
        Reference state fixed entry positive).trans which)
    exact (observeStore_seq compare arms environment Reference state read).trans
      (congrArg (fun after => observeStore after read) fixedBit)

/-- On an active paid slot, the real observation is that of the selected physical round. -/
lemma selectedSlot_active_observation (fits : slot < 2 ^ countWidth)
    (fixed : fixedCount reads state count) (selected : slot < count) :
    observeStore ((selectedSlot reads slot round).execute environment Reference state) read =
      observeStore (round.execute environment Reference
        ((selectSlot (model := model) reads slot).execute environment Reference state)) read := by
  let idle := Circuit.id (model := model) (allowAllocation := true) ctx
  let source := (selectSlot (model := model) reads slot).execute environment Reference state
  exact (selectedSlot_observation reads slot count round environment Reference state read
    fits fixed (decide_eq_true selected)).trans
    (observeStore_conditional round idle environment Reference true source read)

/-- On an idle paid slot, the same program updates only its classical comparison cells. -/
lemma selectedSlot_idle_observation (fits : slot < 2 ^ countWidth)
    (fixed : fixedCount reads state count) (idle : count ≤ slot) :
    observeStore ((selectedSlot reads slot round).execute environment Reference state) read =
      observeStore ((selectSlot (model := model) reads slot).execute
        environment Reference state) read := by
  let skip := Circuit.id (model := model) (allowAllocation := true) ctx
  let source := (selectSlot (model := model) reads slot).execute environment Reference state
  calc
    _ = observeStore (Circuit.conditionalClassicalPart environment round skip false source)
        read := selectedSlot_observation reads slot count round environment Reference state read
          fits fixed (decide_eq_false (Nat.not_lt_of_ge idle))
    _ = observeStore (skip.execute environment Reference source) read :=
      observeStore_conditional round skip environment Reference false source read
    _ = observeStore source read := observeStore_id environment Reference source read

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
