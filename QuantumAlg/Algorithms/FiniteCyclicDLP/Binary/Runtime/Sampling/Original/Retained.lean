/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Original.Probability
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Ready

/-! # The actual sampling prefix installs the precise product law and retains its admission data -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] (source : KnownOrderProblem G)
    {ctx : RuntimeCtx .quantum} {countWidth capacity : Nat}

local notation "geom" => Geometry.ofProblem source
local notation "m" => Geometry.model geom G
local notation "t" => OrderPreparation.width source
local notation "width" => (OrderPreparation.width source + OrderPreparation.width source)
local notation "environment" => sourceEnvironment geom source rfl

private structure RetainedSlotRefs
    (order : CInputRef ctx (.unsignedWord ((geom).orderWidth + 1)))
    (scratch : CWriteRef ctx (.finite 2)) (reads : RetryReads ctx countWidth)
    (destinations : Fin capacity → Fin width → CWriteRef ctx (.finite 2)) : Prop where
  pairwiseKeys : Function.Injective (fun pair : Fin capacity × Fin width =>
    (destinations pair.1 pair.2).key)
  sampleApart : ∀ slot, AvailableRead scratch reads (actualSample source destinations slot)
  orderApart : AvailableRead scratch reads order
  countResetApart : scratch.key ∉ reads.count.storageKeys
  orderCellApart : ∀ slot bit, (destinations slot bit).key ∉ order.storageKeys
  countCellApart : ∀ slot bit, (destinations slot bit).key ∉ reads.count.storageKeys

omit [Fintype G] in
private lemma order_sample_apart
    (order : CInputRef ctx (.unsignedWord ((geom).orderWidth + 1)))
    (destinations : Fin capacity → Fin width → CWriteRef ctx (.finite 2))
    (different : ∀ slot bit, (destinations slot bit).key ∉ order.storageKeys)
    (slot : Fin capacity) :
    List.Disjoint order.storageKeys (actualSample source destinations slot).storageKeys := by
  apply List.disjoint_left.mpr
  intro key orderKey sampled
  obtain ⟨bit, same⟩ := (nativeSample_keys geom (destinations slot) key).mp sampled
  exact different slot bit (same ▸ orderKey)

/-- Actual native slots preserve the exact admitted order and count during the product law. -/
lemma originalSampling_retainedLaw
    (order : CInputRef ctx (.unsignedWord ((geom).orderWidth + 1)))
    (prep : Circuit m ctx ctx) (layout : (geom).layout.wires = ctx.quantumLayout.wires)
    (qubits : ∀ position : Fin ctx.systemCount, (ctx.quantumLayout.wire position).dimension = 2)
    (scratch : CWriteRef ctx (.finite 2)) (reads : RetryReads ctx countWidth)
    (destinations : Fin capacity → Fin width → CWriteRef ctx (.finite 2))
    (keys : RetainedSlotRefs source order scratch reads destinations)
    (fits : (geom).orderWidth + 1 ≤ t) (withinOrder : source.order < 2 ^ ((geom).orderWidth + 1))
    (path : Store ctx → prep.Path)
    (prepared : Circuit.HasStoreUnitaryRecordOn
      (fun store => (store.read order).toNat = source.order) prep
      (fun store => (store, path store))
      (fun _ => sourcePreparation layout source.order_pos withinOrder fits
        (Binary.Oracle.interpretation source)) environment)
    (count : Nat) (fitsCount : count ≤ capacity) (fitsSlots : capacity ≤ 2 ^ countWidth)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((m).HiddenState × History)) (normalized : state.IsNormalized)
    (ready : SamplingReady source order reads count state) :
    let sampling := selectedSampling reads capacity Fin.val
      (actualRound source layout prep qubits scratch destinations)
    let after := sampling.execute environment Reference state
    let normal : after.IsNormalized :=
      (sampling.execute_mass environment Reference state).trans normalized
    (after.toPMF normal).map (fun row => observedPrefix fitsCount (fun store slot =>
      Reusable.observedOutcome source (store.read (actualSample source destinations slot)))
        row.1) =
      PMF.independentReplicateVector
        (Binary.outcomePMF source (OrderExecution.canonicalExpansion source)) count ∧
    SamplingReady source order reads count after := by
  let round := actualRound source layout prep qubits scratch destinations
  let sample := actualSample source destinations
  let sampling := selectedSampling reads capacity Fin.val round
  let after := sampling.execute environment Reference state
  let normal : after.IsNormalized :=
    (sampling.execute_mass environment Reference state).trans normalized
  refine ⟨?_, ?_⟩
  · apply paidPrefix_toPMF fitsCount (fun store slot =>
      Reusable.observedOutcome source (store.read (sample slot))) state after normalized normal
    intro outcomes left right
    have product := originalSampling_reference_product source layout prep order fits withinOrder
      path prepared qubits scratch reads count destinations fitsSlots keys.pairwiseKeys
      keys.sampleApart keys.orderApart.1 keys.orderApart.2.1 keys.orderApart.2.2
      keys.countResetApart keys.orderCellApart keys.countCellApart outcomes order keys.orderApart
      (order_sample_apart source order destinations keys.orderCellApart)
      (fun _ => 1) state ready left right
    simpa only [sampleFactor, bornFactor, one_mul] using product
  · refine selectedSampling_keepsReady order reads environment capacity Fin.val round
      ?_ Reference state ready
    intro slot Ref H finite entry started
    let measurements := List.ofFn (nativeReadout geom layout (destinations slot))
    have avoids {shape : CShape} (read : CInputRef ctx shape)
        (disjoint : ∀ bit, (destinations slot bit).key ∉ read.storageKeys) :
        ∀ item ∈ measurements, item.output.key ∉ read.storageKeys := by
      intro item present
      obtain ⟨bit, rfl⟩ := List.mem_ofFn.mp present
      have key : (nativeReadout geom layout (destinations slot) bit).output.key =
          (destinations slot bit).key := QubitReadouts.readout_key _ _ _
      rw [key]
      exact disjoint bit
    exact selectedSlot_original_ready source.order layout prep order environment path
        (fun _ => sourcePreparation layout source.order_pos withinOrder fits
          (Binary.Oracle.interpretation source)) prepared qubits scratch measurements reads count
        slot.val (slot.isLt.trans_le fitsSlots) keys.orderApart.1 keys.orderApart.2.1
        (avoids reads.count (keys.countCellApart slot)) (avoids order (keys.orderCellApart slot))
        keys.countResetApart keys.orderApart.2.2 entry started

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
