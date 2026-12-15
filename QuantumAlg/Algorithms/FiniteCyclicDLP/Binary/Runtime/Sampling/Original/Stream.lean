/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Original.Readiness

/-! # The actual admitted prefix has the original independent outcome factors -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

universe u

private lemma nativeSample_keys {ctx : RuntimeCtx .quantum} (geometry : Geometry)
    (cells : Fin (geometry.phaseWidth + geometry.phaseWidth) → CWriteRef ctx (.finite 2))
    (key : StorageKey) :
    key ∈ (nativeSample geometry cells).storageKeys ↔ ∃ bit, key = (cells bit).key := by
  change (key ∈ (List.ofFn (fun index => [(cells index).key])).flatten) ↔ _
  constructor
  · intro member
    obtain ⟨keys, listed, keyPresent⟩ := List.mem_flatten.mp member
    obtain ⟨bit, rfl⟩ := List.mem_ofFn.mp listed
    exact ⟨bit, List.mem_singleton.mp keyPresent⟩
  · rintro ⟨bit, rfl⟩
    exact List.mem_flatten.mpr ⟨[(cells bit).key], List.mem_ofFn.mpr ⟨bit, rfl⟩,
      List.mem_singleton_self _⟩

variable {G : Type u} [Group G] [Fintype G] (source : KnownOrderProblem G)
    {ctx : RuntimeCtx .quantum} {countWidth capacity : Nat}

local notation "geom" => Geometry.ofProblem source
local notation "m" => Geometry.model geom G
local notation "environment" => sourceEnvironment geom source rfl
local notation "width" => (OrderPreparation.width source + OrderPreparation.width source)
local notation "expansion" => OrderExecution.canonicalExpansion source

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
    (scratch : CWriteRef ctx (.finite 2)) (reads : RetryReads ctx countWidth) (count : Nat)
    (cells : Fin capacity → Fin (OrderPreparation.width source + OrderPreparation.width source) →
      CWriteRef ctx (.finite 2))

private def actualSample (slot : Fin capacity) : CInputRef ctx (.fixedVector width (.finite 2)) :=
  nativeSample geom (cells slot)

private def actualRound (slot : Fin capacity) : Circuit m ctx ctx :=
  roundWithPreparation prepare layout qubits (List.ofFn (nativeReadout geom layout (cells slot)))
    scratch

private def AvailableRead {shape : CShape} (read : CInputRef ctx shape) : Prop :=
  reads.slot.key ∉ read.storageKeys ∧ reads.active.key ∉ read.storageKeys ∧
    scratch.key ∉ read.storageKeys

include fits within path prepared in
/-- Every selected sample factor comes from the same complete paid loop and original operator. -/
lemma originalSampling_reference_product
    (capacityFits : capacity ≤ 2 ^ countWidth)
    (allDistinct : Function.Injective (fun address : Fin capacity × Fin width =>
      (cells address.1 address.2).key))
    (awayFromControl : ∀ slot, AvailableRead scratch reads (actualSample source cells slot))
    (slotAside : reads.slot.key ∉ order.storageKeys) (activeAside : reads.active.key ∉
      order.storageKeys)
    (orderScratch : scratch.key ∉ order.storageKeys)
    (countScratch : scratch.key ∉ reads.count.storageKeys)
    (orderCell : ∀ slot bit, (cells slot bit).key ∉ order.storageKeys)
    (countCell : ∀ slot bit, (cells slot bit).key ∉ reads.count.storageKeys)
    (outcomes : Fin capacity → TerminalZMeasure.Outcome width)
    {shape : CShape} (observed : CInputRef ctx shape)
    (untouched : AvailableRead scratch reads observed)
    (readsElsewhere : ∀ slot, List.Disjoint observed.storageKeys
      (actualSample source cells slot).storageKeys)
    (weight : shape.Value → ℂ)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((m).HiddenState × History))
    (ready : SamplingReady source order reads count state)
    (left right : Reference.Index) :
    let program := selectedSampling reads capacity Fin.val
      (actualRound source layout prepare qubits scratch cells)
    ExecutionState.referenceFiberSum (program.execute environment Reference state)
      (fun row _ => weight (row.1.read observed) *
        ∏ slot : Fin capacity, sampleFactor count (Reusable.observedOutcome source)
          outcomes slot (row.1.read (actualSample source cells slot))) left right =
    ExecutionState.referenceFiberSum state (fun row _ => weight (row.1.read observed) *
      ∏ slot : Fin capacity, bornFactor count outcomes
        (fun outcome => ((Binary.outcomePMF source expansion outcome).toReal : ℂ)) slot)
      left right := by
  let round := actualRound source layout prepare qubits scratch cells
  let sample := actualSample source cells
  let readyState {H : Type} [Fintype H] (state : State ctx Reference ((m).HiddenState × H)) :=
    SamplingReady source order reads count state
  have readKeys (slot : Fin capacity) (bit : Fin width) :
      (cells slot bit).key ∈ (sample slot).storageKeys :=
    (nativeSample_keys geom (cells slot) _).mpr ⟨bit, rfl⟩
  have allApart {first second : Fin capacity} (different : first ≠ second) :
      List.Disjoint (sample first).storageKeys (sample second).storageKeys := by
    apply List.disjoint_left.mpr
    intro key firstSeen secondSeen
    obtain ⟨a, leftKey⟩ := (nativeSample_keys geom (cells first) key).mp firstSeen
    obtain ⟨b, rightKey⟩ := (nativeSample_keys geom (cells second) key).mp secondSeen
    have same : (first, a) = (second, b) := allDistinct (leftKey.symm.trans rightKey)
    exact different (congrArg Prod.fst same)
  have valid (slot : Fin capacity) : slot.val < 2 ^ countWidth := slot.isLt.trans_le capacityFits
  have keeps (slot : Fin capacity) {H : Type} [Fintype H]
      (initial : State ctx Reference ((m).HiddenState × H)) (prior : readyState initial) :
      readyState ((selectedSlot reads slot.val (round slot)).execute environment Reference
        initial) := by
    let list := List.ofFn (nativeReadout geom layout (cells slot))
    have avoids {readShape : CShape} (read : CInputRef ctx readShape)
        (free : ∀ bit, (cells slot bit).key ∉ read.storageKeys) :
        ∀ item ∈ list, item.output.key ∉ read.storageKeys := by
      intro item inList
      obtain ⟨bit, rfl⟩ := List.mem_ofFn.mp inList
      exact (QubitReadouts.readout_key _ _ _).symm ▸ free bit
    exact selectedSlot_original_ready source.order layout prepare order environment path
      (fun _ => sourcePreparation layout source.order_pos within fits
        (Binary.Oracle.interpretation source)) prepared qubits scratch list reads count slot.val
      (valid slot) slotAside activeAside
      (avoids reads.count (countCell slot)) (avoids order (orderCell slot))
      countScratch orderScratch initial prior
  refine selectedSampling_product_reference reads count environment sample
    (Reusable.observedOutcome source) outcomes
    (fun outcome => ((Binary.outcomePMF source expansion outcome).toReal : ℂ)) round readyState
    (AvailableRead scratch reads) ?_ keeps ?_ allApart capacity id Function.injective_id
    observed untouched readsElsewhere weight state ready left right
  · intro otherShape other slot free
    obtain ⟨notSlot, notActive, notReset⟩ := awayFromControl slot
    exact ⟨fun inList => (List.mem_append.mp inList).elim free.1 notSlot,
      fun inList => (List.mem_append.mp inList).elim free.2.1 notActive,
      fun inList => (List.mem_append.mp inList).elim free.2.2 notReset⟩
  · intro slot otherShape other free separate weigh H _ initial prior leftRef rightRef
    have distinct : Function.Injective (fun bit => (cells slot bit).key) := by
      intro first second identified
      have same : (slot, first) = (slot, second) := allDistinct identified
      exact congrArg Prod.snd same
    have resetAside : scratch.key ∉ (CInputRef.product other (sample slot)).storageKeys :=
      fun inList => (List.mem_append.mp inList).elim free.2.2 (awayFromControl slot).2.2
    exact selectedSlot_original_born source layout prepare order fits within path prepared qubits
      scratch reads count slot (valid slot) (cells slot) distinct other weigh
      (fun bit => fun member => List.disjoint_left.mp separate member (readKeys slot bit))
      resetAside free.1 free.2.1 slotAside activeAside outcomes initial prior.countValue
      prior.orderValue prior.zeroBank leftRef rightRef

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
