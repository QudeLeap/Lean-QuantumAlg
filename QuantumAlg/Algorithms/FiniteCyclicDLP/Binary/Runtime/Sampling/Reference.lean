/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Observation
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Selection
import all QuantumAlg.Core.Execution.Measurement.Fibers
import all QuantumAlg.Core.Execution.Basis.Seeded.Allocation

/-! # The real paid selection branches carry the same retained reference coefficients -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalRoutines

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {countWidth : Nat} (reads : RetryReads ctx countWidth) (environment : model.Environment)

private lemma selectorRead {shape : CShape} (observed : CInputRef ctx shape) (slot : Nat)
    (left : reads.slot.key ∉ observed.storageKeys) (right : reads.active.key ∉ observed.storageKeys)
    (store : Store ctx) :
    (selectSlotRecord (model := model) reads slot store).1.read observed = store.read observed := by
  let loaded := loaded (model := model) reads slot store
  change (loaded.applyOp (compareOp reads)).read observed = _
  exact (Store.read_applyOp_of_not_mem_storageKeys _ (compareOp reads) observed right).trans
    (ConstantWord.constantWord_fold_read_other (model := model) reads.slot _ observed left store)

variable {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))

/-- Paying for one comparison preserves any reference weight on its actual unchanged reads. -/
lemma selectSlot_keeps_reference {shape : CShape} (observed : CInputRef ctx shape) (slot : Nat)
    (left : reads.slot.key ∉ observed.storageKeys) (right : reads.active.key ∉ observed.storageKeys)
    (weight : shape.Value → ℂ) (leftRef rightRef : Reference.Index) :
    ExecutionState.referenceFiberSum ((selectSlot (model := model) reads slot).execute
      environment Reference state) (fun row _ => weight (row.1.read observed)) leftRef rightRef =
      ExecutionState.referenceFiberSum state (fun row _ => weight (row.1.read observed))
        leftRef rightRef := by
  rw [selectSlot_actual, ExecutionState.referenceFiberSum_mapClassical]
  simp only [selectorRead reads observed slot left right]

/-- The real selection adds no quantum operation to its actual Store-conditioned input. -/
lemma selectSlot_quantumMarginal (slot : Nat) :
    ((selectSlot (model := model) reads slot).execute environment Reference
      state).quantumMarginal = state.quantumMarginal := by
  rw [selectSlot_actual, ExecutionState.mapClassical_quantumMarginal]

/-- The selected comparison leaves each disjoint input read in its original supported fiber. -/
lemma selectSlot_keeps_supported_read {shape : CShape} (observed : CInputRef ctx shape)
    (slot : Nat) (left : reads.slot.key ∉ observed.storageKeys)
    (right : reads.active.key ∉ observed.storageKeys) (accept : shape.Value → Prop)
    (prior : ∀ row, 0 < (state.block row).mass → accept (row.1.read observed)) :
    ∀ row, 0 < (((selectSlot (model := model) reads slot).execute environment Reference
      state).block row).mass → accept (row.1.read observed) := by
  intro row positive
  rw [selectSlot_actual] at positive
  obtain ⟨original, update, live⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff state _ row).mp positive
  have equal : (selectSlotRecord (model := model) reads slot original.1).1 = row.1 :=
    congrArg Prod.fst update
  rw [← equal, selectorRead reads observed slot left right]
  exact prior original live

/-- Keeping the real quantum system while recording the comparison preserves the seed. -/
lemma selectSlot_seeded (slot : Nat) (seed : ctx.register.Index)
    (starting : BasisSeeded.Holds seed state) :
    BasisSeeded.Holds seed ((selectSlot (model := model) reads slot).execute environment
      Reference state) := by
  rw [selectSlot_actual]
  intro original left right leftRef rightRef
  by_cases on : left = seed ∧ right = seed
  · obtain ⟨rfl, rfl⟩ := on
    exact (ite_eq_left ⟨rfl, rfl⟩).symm
  · rw [ite_eq_right on]
    let update (store : Store ctx) := (selectSlotRecord (model := model) reads slot store).1
    let label (row : Store ctx × (model.HiddenState × History)) :=
      (row.2.1, (row.2.2, (selectSlotRecord (model := model) reads slot row.1).2))
    have zero := BasisSeeded.mapStore_entry_zero state update label original
      (left, leftRef) (right, rightRef)
      (BasisSeeded.outside_entry seed state starting left right leftRef rightRef on)
    rw [← BasisSeeded.store_matrix]
    rw [ExecutionState.executionState_mapClassical_comp_instances (result := Classical.decEq _)]
    rw [ExecutionState.executionState_mapClassical_comp_instances
      (result := Classical.decEq _)] at zero
    exact zero

variable (slot count : Nat) (round : Circuit model ctx ctx)

private lemma observe_reference {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Earlier V : Type} [Fintype Earlier] [Fintype V] {Reference : Register}
    (input : State ctx Reference Earlier)
    (read : Store ctx → V) (weight : V → ℂ) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum (observeStore input read) (fun value _ => weight value)
      left right =
      ExecutionState.referenceFiberSum input (fun row _ => weight (read row.1)) left right := by
  unfold observeStore
  exact ExecutionState.referenceFiberSum_mapClassical input _ _ _ _

/-- An active selected slot contributes the true round's reference coefficient on its actual
post-comparison input. -/
lemma selectedSlot_active_reference (weight : Store ctx → ℂ) (fits : slot < 2 ^ countWidth)
    (fixed : fixedCount reads state count) (runs : slot < count)
    (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((selectedSlot reads slot round).execute environment Reference state)
      (fun row _ => weight row.1) left right =
      ExecutionState.referenceFiberSum (round.execute environment Reference
        ((selectSlot (model := model) reads slot).execute environment Reference state))
        (fun row _ => weight row.1) left right := by
  have actual := selectedSlot_active_observation reads slot count round environment Reference
    state (fun store : Store ctx => store) fits fixed runs
  have entry := congrArg
    (fun observation : ExecutionState (Store ctx) (ctx.register.prod Reference) =>
      ExecutionState.referenceFiberSum observation (fun value _ => weight value) left right) actual
  simpa only [observe_reference] using entry

/-- An idle slot has exactly the paid selector's reference coefficient and emits no new sample. -/
lemma selectedSlot_idle_reference (weight : Store ctx → ℂ) (fits : slot < 2 ^ countWidth)
    (fixed : fixedCount reads state count) (idle : count ≤ slot)
    (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((selectedSlot reads slot round).execute environment Reference state)
      (fun row _ => weight row.1) left right =
      ExecutionState.referenceFiberSum
        ((selectSlot (model := model) reads slot).execute environment Reference state)
        (fun row _ => weight row.1) left right := by
  have actual := selectedSlot_idle_observation reads slot count round environment Reference
    state (fun store : Store ctx => store) fits fixed idle
  have entry := congrArg
    (fun observation : ExecutionState (Store ctx) (ctx.register.prod Reference) =>
      ExecutionState.referenceFiberSum observation (fun value _ => weight value) left right) actual
  simpa only [observe_reference] using entry

private lemma observeStore_same_seed {kind : ProblemKind} {localCtx : RuntimeCtx kind}
    {Before After : Type} [Fintype Before] [Fintype After] {Ref : Register}
    (source : State localCtx Ref Before) (target : State localCtx Ref After)
    (seed : localCtx.register.Index) (ready : BasisSeeded.Holds seed source)
    (same : observeStore target (fun store => store) = observeStore source (fun store => store)) :
    BasisSeeded.Holds seed target := by
  intro store left right leftRef rightRef
  have observed := congrArg (fun image : ExecutionState (Store localCtx)
    (localCtx.register.prod Ref) => (image.block store).matrix) same
  change ((target.mapClassical fun row => row.1).block store).matrix =
    ((source.mapClassical fun row => row.1).block store).matrix at observed
  rw [BasisSeeded.store_matrix, BasisSeeded.store_matrix] at observed
  rw [observed]
  exact ready store left right leftRef rightRef

/-- Runtime selection preserves the zero seed when its genuine round reestablishes it. -/
lemma selectedSlot_seed_ready (fits : slot < 2 ^ countWidth)
    (fixed : fixedCount reads state count) (seed : ctx.register.Index)
    (initial : BasisSeeded.Holds seed state)
    (finished : BasisSeeded.Holds seed (round.execute environment Reference
      ((selectSlot (model := model) reads slot).execute environment Reference state))) :
    BasisSeeded.Holds seed
      ((selectedSlot reads slot round).execute environment Reference state) := by
  by_cases active : slot < count
  · have relation := selectedSlot_active_observation reads slot count round environment Reference
      state (fun store : Store ctx => store) fits fixed active
    exact observeStore_same_seed _ _ seed finished relation
  · have relation := selectedSlot_idle_observation reads slot count round environment Reference
      state (fun store : Store ctx => store) fits fixed (Nat.le_of_not_gt active)
    exact observeStore_same_seed _ _ seed (selectSlot_seeded reads environment state slot seed
      initial) relation

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
