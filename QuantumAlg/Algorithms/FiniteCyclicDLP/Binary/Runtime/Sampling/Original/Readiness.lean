/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Original
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.RetainedCount
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Seed
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Retained.Supported

/-! # The actual selected round maintains count, borrowed order and bank seed jointly -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

universe u

private structure SamplingReadyFor {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {wordWidth countWidth : Nat} (order : CInputRef ctx (.unsignedWord wordWidth)) (N : Nat)
    (reads : RetryReads ctx countWidth) (count : Nat) (seed : ctx.register.Index)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) : Prop where
  countValue : fixedCount (model := model) reads state count
  orderValue : ∀ row, 0 < (state.block row).mass → (row.1.read order).toNat = N
  zeroBank : BasisSeeded.Holds seed state

private lemma ready_after_comparison {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {orderWidth countWidth : Nat} (N : Nat)
    (order : CInputRef ctx (.unsignedWord orderWidth))
    (environment : model.Environment) (reads : RetryReads ctx countWidth) (count slot : Nat)
    (slotAside : reads.slot.key ∉ order.storageKeys)
    (activeAside : reads.active.key ∉ order.storageKeys) (seed : ctx.register.Index)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (ready : SamplingReadyFor (model := model) order N reads count seed state) :
    SamplingReadyFor (model := model) order N reads count seed
      ((selectSlot (model := model) reads slot).execute environment Reference state) := by
  refine ⟨?_, ?_, ?_⟩
  · exact selectSlot_fixedCount reads environment slot count Reference state ready.countValue
  · exact selectSlot_keeps_supported_read reads environment state order slot slotAside activeAside
      (fun value => value.toNat = N) ready.orderValue
  · exact selectSlot_seeded reads environment state slot seed ready.zeroBank

variable {G : Type u} [Group G] [Fintype G] {ctx : RuntimeCtx .quantum} {countWidth : Nat}

private abbrev SamplingReadyN {geometry : Geometry}
    (order : CInputRef ctx (.unsignedWord (geometry.orderWidth + 1))) (N : Nat)
    (reads : RetryReads ctx countWidth) (count : Nat)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((geometry.model G).HiddenState × History)) :=
  SamplingReadyFor (model := geometry.model G) order N reads count ctx.quantumLayout.zeroLabel
    state

private abbrev SamplingReady (source : KnownOrderProblem G)
    (order : CInputRef ctx (.unsignedWord ((Geometry.ofProblem source).orderWidth + 1)))
    (reads : RetryReads ctx countWidth) (count : Nat)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (((Geometry.ofProblem source).model G).HiddenState × History)) :=
  SamplingReadyN (G := G) (geometry := Geometry.ofProblem source) order source.order reads count
    state

variable {geometry : Geometry} (N : Nat)
    (layout : geometry.layout.wires = ctx.quantumLayout.wires)
    (prepare : Circuit (geometry.model G) ctx ctx)
    (order : CInputRef ctx (.unsignedWord (geometry.orderWidth + 1)))
    (environment : (geometry.model G).Environment)
    (path : Store ctx → prepare.Path) (operator : Store ctx → UnitaryOperator ctx.register)
    (prepared : Circuit.HasStoreUnitaryRecordOn
      (fun store => (store.read order).toNat = N) prepare
      (fun store => (store, path store)) operator environment)
    (qubits : ∀ position : Fin ctx.systemCount, (ctx.quantumLayout.wire position).dimension = 2)
    (scratch : CWriteRef ctx (.finite 2)) (readouts : List (ZReadout ctx))
    (reads : RetryReads ctx countWidth) (count slot : Nat)

local notation "m" => Geometry.model geometry G


include path operator prepared in
private lemma round_original_ready
    (outsideCount : ∀ item ∈ readouts, item.output.key ∉ reads.count.storageKeys)
    (outsideOrder : ∀ item ∈ readouts, item.output.key ∉ order.storageKeys)
    (resetCount : scratch.key ∉ reads.count.storageKeys)
    (resetOrder : scratch.key ∉ order.storageKeys)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((m).HiddenState × History))
    (ready : SamplingReadyN (G := G) (geometry := geometry) order N reads count state) :
    SamplingReadyN (G := G) (geometry := geometry) order N reads count
      ((roundWithPreparation prepare layout qubits readouts scratch).execute environment
        Reference state) := by
  have record := prepared Reference state ready.orderValue
  exact ⟨round_supported_keepsRead prepare layout qubits readouts scratch environment
      reads.count (fun value => value.toNat = count) path operator outsideCount resetCount
      state record ready.countValue,
    round_supported_keepsRead prepare layout qubits readouts scratch environment
      order (fun value => value.toNat = N) path operator outsideOrder resetOrder
      state record ready.orderValue,
    round_reference_seeded prepare layout qubits readouts scratch environment state⟩

private lemma samplingReady_of_same_observation
    {Reference : Register} {H K : Type} [Fintype H] [Fintype K]
    (prior : State ctx Reference ((m).HiddenState × H))
    (next : State ctx Reference ((m).HiddenState × K))
    (ready : SamplingReadyN (G := G) (geometry := geometry) order N reads count prior)
    (same : observeStore next (fun store => store) = observeStore prior (fun store => store)) :
    SamplingReadyN (G := G) (geometry := geometry) order N reads count next := by
  refine ⟨?_, ?_, observeStore_same_seed prior next ctx.quantumLayout.zeroLabel
    ready.zeroBank same⟩
  · exact (observeStore_supported next id (fun store => (store.read reads.count).toNat = count)).mp
      (same.symm ▸ (observeStore_supported prior id
        (fun store => (store.read reads.count).toNat = count)).mpr ready.countValue)
  · exact (observeStore_supported next id (fun store => (store.read order).toNat = N)).mp
      (same.symm ▸ (observeStore_supported prior id
        (fun store => (store.read order).toNat = N)).mpr ready.orderValue)

include path operator prepared in
/-- The real stored-bit selector and physical reset maintain each premise for the next slot. -/
lemma selectedSlot_original_ready (representable : slot < 2 ^ countWidth)
    (slotAside : reads.slot.key ∉ order.storageKeys) (activeAside : reads.active.key ∉
      order.storageKeys)
    (outsideCount : ∀ item ∈ readouts, item.output.key ∉ reads.count.storageKeys)
    (outsideOrder : ∀ item ∈ readouts, item.output.key ∉ order.storageKeys)
    (resetCount : scratch.key ∉ reads.count.storageKeys)
    (resetOrder : scratch.key ∉ order.storageKeys)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((m).HiddenState × History))
    (ready : SamplingReadyN (G := G) (geometry := geometry) order N reads count state) :
    let round := roundWithPreparation prepare layout qubits readouts scratch
    SamplingReadyN (G := G) (geometry := geometry) order N reads count
      ((selectedSlot reads slot round).execute environment Reference state) := by
  let compare := selectSlot (model := m) reads slot
  let middle := compare.execute environment Reference state
  let round := roundWithPreparation prepare layout qubits readouts scratch
  let result := (selectedSlot reads slot round).execute environment Reference state
  have compared := ready_after_comparison (model := m) N order environment reads count slot
    slotAside activeAside ctx.quantumLayout.zeroLabel state ready
  by_cases running : slot < count
  · let after := round.execute environment Reference middle
    have completed := round_original_ready N layout prepare order environment path operator
      prepared qubits scratch readouts reads count outsideCount outsideOrder resetCount resetOrder
      middle compared
    have observed := selectedSlot_active_observation reads slot count round environment Reference
      state (fun store => store) representable ready.countValue running
    exact samplingReady_of_same_observation N order reads count after result completed observed
  · have observed := selectedSlot_idle_observation reads slot count round environment Reference
      state (fun store => store) representable ready.countValue (Nat.le_of_not_gt running)
    exact samplingReady_of_same_observation N order reads count middle result compared observed

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
