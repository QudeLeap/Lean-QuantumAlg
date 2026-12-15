/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Product
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Original.Born
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Original.Readout.Scope
import all QuantumAlg.Core.Execution.Measurement.Readout

/-! # Each paid slot contributes its actual selected factor on the original Fourier sample -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

universe u

variable {G : Type u} [Group G] [Fintype G] (source : KnownOrderProblem G)
    {ctx : RuntimeCtx .quantum}

local notation "geom" => Geometry.ofProblem source
local notation "m" => Geometry.model geom G
local notation "width" => (Geometry.phaseWidth geom + Geometry.phaseWidth geom)
local notation "expansion" => OrderExecution.canonicalExpansion source

private lemma actualMeasuredStore_frame (readouts : List (ZReadout ctx))
    (store : Store ctx) (basis : ctx.register.Index)
    {shape : CShape} (seen : CInputRef ctx shape)
    (apart : ∀ item ∈ readouts, item.output.key ∉ seen.storageKeys) :
    (actualMeasuredStore (geometry := geom) (G := G) readouts store basis).read seen =
      store.read seen := by
  induction readouts generalizing store with
  | nil => rfl
  | cons first rest ih =>
    let after := store.write first.output (.finite (basis first.wire))
    change (actualMeasuredStore (geometry := geom) (G := G) rest after basis).read seen = _
    exact (ih after (fun item present => apart item (.tail first present))).trans
      (Store.read_write_of_not_mem_storageKeys store first.output _ seen
        (apart first (.head _)))

private lemma nativeReadout_keeps_read
    (layout : (geom).layout.wires = ctx.quantumLayout.wires)
    (cells : Fin width → CWriteRef ctx (.finite 2))
    (store : Store ctx) (basis : ctx.register.Index)
    {shape : CShape} (seen : CInputRef ctx shape)
    (elsewhere : ∀ bit, (cells bit).key ∉ seen.storageKeys) :
    (actualMeasuredStore (geometry := geom) (G := G)
      (List.ofFn (nativeReadout geom layout cells)) store basis).read seen = store.read seen := by
  apply actualMeasuredStore_frame
  intro item present
  obtain ⟨bit, rfl⟩ := List.mem_ofFn.mp present
  exact (QubitReadouts.readout_key _ _ _).symm ▸ elsewhere bit

variable (layout : (Geometry.ofProblem source).layout.wires = ctx.quantumLayout.wires)
    (prepare : Circuit ((Geometry.ofProblem source).model G) ctx ctx)
    (order : CInputRef ctx (.unsignedWord ((Geometry.ofProblem source).orderWidth + 1)))
    (fits : Binary.groupWidth source + 1 ≤ OrderPreparation.width source)
    (within : source.order < 2 ^ (Binary.groupWidth source + 1))
    (path : Store ctx → prepare.Path)
    (prepared : Circuit.HasStoreUnitaryRecordOn
      (fun store => (store.read order).toNat = source.order) prepare
      (fun store => (store, path store)) (fun _ => sourcePreparation layout source.order_pos
        within fits (Binary.Oracle.interpretation source))
      (sourceEnvironment (Geometry.ofProblem source) source rfl))
    (qubits : ∀ position : Fin ctx.systemCount, (ctx.quantumLayout.wire position).dimension = 2)
    (scratch : CWriteRef ctx (.finite 2))

include fits within path prepared in
/-- Active and idle outcomes are read from the same native comparison and original round. -/
lemma selectedSlot_original_born {countWidth slots : Nat} (reads : RetryReads ctx countWidth)
    (count : Nat) (slot : Fin slots) (representable : slot.val < 2 ^ countWidth)
    (cells : Fin width → CWriteRef ctx (.finite 2))
    (distinct : Function.Injective (fun index => (cells index).key))
    {shape : CShape} (observed : CInputRef ctx shape) (weight : shape.Value → ℂ)
    (aside : ∀ bit, (cells bit).key ∉ observed.storageKeys)
    (resetAside : scratch.key ∉ (CInputRef.product observed (nativeSample geom cells)).storageKeys)
    (slotAside : reads.slot.key ∉ observed.storageKeys) (activeAside : reads.active.key ∉
      observed.storageKeys)
    (slotOrder : reads.slot.key ∉ order.storageKeys)
    (activeOrder : reads.active.key ∉ order.storageKeys)
    (outcomes : Fin slots → TerminalZMeasure.Outcome width)
    {Reference : Register} {History : Type} [Fintype History] (state : State ctx Reference
      ((m).HiddenState × History))
    (heldCount : fixedCount (model := m) reads state count)
    (heldOrder : ∀ row, 0 < (state.block row).mass → (row.1.read order).toNat = source.order)
    (seed : BasisSeeded.Holds ctx.quantumLayout.zeroLabel state)
    (left right : Reference.Index) :
    let environment := sourceEnvironment geom source rfl
    let round := roundWithPreparation prepare layout qubits
      (List.ofFn (nativeReadout geom layout cells)) scratch
    let sample := nativeSample geom cells
    ExecutionState.referenceFiberSum
      ((selectedSlot reads slot.val round).execute environment Reference state)
      (fun row _ => weight (row.1.read observed) *
        sampleFactor count (Reusable.observedOutcome source) outcomes slot (row.1.read sample))
      left right =
    ExecutionState.referenceFiberSum state
      (fun row _ => weight (row.1.read observed) *
        bornFactor count outcomes
          (fun outcome => ((Binary.outcomePMF source expansion outcome).toReal : ℂ)) slot)
      left right := by
  let environment := sourceEnvironment geom source rfl
  let round := roundWithPreparation prepare layout qubits
    (List.ofFn (nativeReadout geom layout cells)) scratch
  let sample := nativeSample geom cells
  let mass := ((Binary.outcomePMF source expansion (outcomes slot)).toReal : ℂ)
  let weigh (store : Store ctx) :=
    weight (store.read observed) *
      sampleFactor count (Reusable.observedOutcome source) outcomes slot (store.read sample)
  let compare := selectSlot (model := m) reads slot.val
  let middle := compare.execute environment Reference state
  by_cases active : slot.val < count
  · have selected := selectedSlot_active_reference reads environment state slot.val count
      round weigh representable heldCount active left right
    have valid := selectSlot_keeps_supported_read reads environment state order slot.val
      slotOrder activeOrder (fun value => value.toNat = source.order) heldOrder
    have zero := selectSlot_seeded reads environment state slot.val ctx.quantumLayout.zeroLabel
      seed
    have actual := round_original_weighted_born source layout prepare order fits within path
      prepared qubits scratch cells distinct observed weight resetAside
      (fun store basis => nativeReadout_keeps_read source layout cells store basis observed aside)
      middle valid zero (outcomes slot) left right
    have readback := selectSlot_keeps_reference reads environment state observed slot.val slotAside
      activeAside (fun value => weight value * mass) left right
    refine selected.trans (Eq.trans ?_ (actual.trans ?_))
    · congr 1
      funext row _
      unfold weigh sampleFactor
      rw [ite_eq_left active]
      dsimp only [sample]
      by_cases agree :
          Reusable.observedOutcome source (row.1.read (nativeSample geom cells)) = outcomes slot
      · simp only [ite_eq_left agree]
      · simp only [ite_eq_right agree]
    · simpa only [bornFactor, ite_eq_left active, mass] using readback
  · have selected := selectedSlot_idle_reference reads environment state slot.val count
      round weigh representable heldCount (Nat.le_of_not_gt active) left right
    have readback := selectSlot_keeps_reference reads environment state observed slot.val
      slotAside activeAside weight left right
    simpa only [weigh, sampleFactor, bornFactor, ite_eq_right active, mul_one] using
      selected.trans (by
        simpa only [weigh, sampleFactor, ite_eq_right active, mul_one] using readback)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
