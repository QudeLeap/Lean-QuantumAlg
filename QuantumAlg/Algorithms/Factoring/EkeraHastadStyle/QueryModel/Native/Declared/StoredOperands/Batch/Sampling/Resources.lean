/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Observation.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Resources.Cells
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Reuse.Reset.Resources
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Resources

/-!
# Same-bank accounting of the complete sixteen actual samples

Both schedules charge the actual source and every paid oracle operand setup.
A later batch pays sixteen real resets; the initial bank prepares once and
then pays for fifteen reuses. Each readout retains the native duration of
its original parallel Hadamard and inverse Fourier layers.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

private abbrev drawPool (N : Nat) : ResourcePool (model N) :=
  StoredSource.drawEventBudget (paidOracle N) N

private abbrev copiedObservationPool (N : Nat) : ResourcePool (model N) :=
  (memberEventBudget N + setupEventBudget N) + ResourcePool.singleton (Batch.copyEvent N)

private abbrev copiedReusePool (N : Nat) : ResourcePool (model N) :=
  (resetEventBudget N + (memberEventBudget N + setupEventBudget N)) +
    ResourcePool.singleton (Batch.copyEvent N)

/-- The physical initial preparation, one fresh sample and all fifteen reuses. -/
def initialSamplingEventBudget (N : Nat) : ResourcePool (model N) :=
  (drawPool N + preparationEventBudget N) +
    (copiedObservationPool N + ResourcePool.scale 15 (copiedReusePool N))

/-- The original redraw and sixteen stored same-bank reuses. -/
def laterSamplingEventBudget (N : Nat) : ResourcePool (model N) :=
  drawPool N + ResourcePool.scale 16 (copiedReusePool N)

private abbrev copiedObservationDepth (N : Nat) (duration : Resource.Event (model N) → Nat) :=
  (memberDuration N duration + setupDuration N duration) + duration (Batch.copyEvent N)

private abbrev copiedReuseDepth (N : Nat) (duration : Resource.Event (model N) → Nat) :=
  (resetDurationBudget N duration + (memberDuration N duration + setupDuration N duration)) +
    duration (Batch.copyEvent N)

/-- Every actual ordered dependency of the first bank uses its independent duration. -/
def initialSamplingDepthBudget (N : Nat) (duration : Resource.Event (model N) → Nat) : Nat :=
  (ResourcePool.weightedCount duration (drawPool N) + preparationDuration N duration) +
    (copiedObservationDepth N duration + 15 * copiedReuseDepth N duration)

/-- Chronological actual depth of one redraw and sixteen same-bank observations. -/
def laterSamplingDepthBudget (N : Nat) (duration : Resource.Event (model N) → Nat) : Nat :=
  ResourcePool.weightedCount duration (drawPool N) + 16 * copiedReuseDepth N duration

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))

private abbrev storage := Batch.storageContext base N
private abbrev emptyStorage := Batch.storage_empty base noQuantum N
private abbrev sourceCtx := Batch.sourceContext base N

private abbrev observation := sampleBody (storage base N) (emptyStorage base noQuantum N) N
  (storageModulus base N modulus) (Batch.parameter base N)

private lemma batchSource_pool (path : (batchSource base N modulus).Path) :
    (batchSource base N modulus).resourcePool path ≤ drawPool N := by
  change ResourcePool.ofList
    ((ShorStyle.Canonical.Sampler.Retained.allocation (model := model N) base N).eventTrace
      path.1 ++ (StoredSource.draw (paidOracle N) N (retainedModulus base N modulus)
        (ShorStyle.Canonical.Sampler.Retained.parameterRef base N)
        (ShorStyle.Canonical.Sampler.Retained.sampleRef base N)).eventTrace path.2) ≤ _
  rw [ShorStyle.Canonical.Sampler.Retained.samplerRetained_allocation_trace, List.nil_append]
  exact StoredSource.draw_pool_le (paidOracle N) N (retainedModulus base N modulus)
    (ShorStyle.Canonical.Sampler.Retained.parameterRef base N)
    (ShorStyle.Canonical.Sampler.Retained.sampleRef base N) path.2

private lemma batchRedraw_pool (path : (batchRedraw base noQuantum N modulus).Path) :
    (batchRedraw base noQuantum N modulus).resourcePool path ≤ drawPool N :=
  StoredSource.draw_pool_le (paidOracle N) N (bankModulus base noQuantum N modulus)
    (Batch.parameterRef base noQuantum N) (Batch.sourceRef base noQuantum N) path

private lemma batchSetup_pool (path : (batchSetup base noQuantum N modulus).Path) :
    (batchSetup base noQuantum N modulus).resourcePool path ≤
      drawPool N + preparationEventBudget N := by
  let source := batchSource base N modulus
  let slots := Native.Batch.Slots.allocate (model := model N) (sourceCtx base N) N
  let prepared := prepare (storage base N) (emptyStorage base noQuantum N) N
  let allocated := allocate (storage base N) (emptyStorage base noQuantum N) N
  change ResourcePool.ofList (source.eventTrace path.1 ++
    (slots.eventTrace path.2.1 ++
      (prepared.eventTrace path.2.2.1 ++ allocated.eventTrace path.2.2.2))) ≤ _
  have slotsSilent : slots.eventTrace path.2.1 = [] :=
    Batch.slots_trace (execution := model N) (sourceCtx base N) N path.2.1
  have allocationSilent : allocated.eventTrace path.2.2.2 = [] :=
    Batch.allocate_trace base noQuantum N path.2.2.2
  rw [slotsSilent, allocationSilent, List.append_nil, List.nil_append, ResourcePool.ofList_append]
  exact add_le_add (batchSource_pool base N modulus path.1)
    (declaredSample_prepare_resourcePool (storage base N) (emptyStorage base noQuantum N) N
      path.2.2.1).le

private lemma batchFirst_pool (path : (batchFirstSample base noQuantum N modulus).Path) :
    (batchFirstSample base noQuantum N modulus).resourcePool path ≤ copiedObservationPool N := by
  let sampled := observation base noQuantum N modulus
  let copied := Batch.copy base noQuantum N 0
  change ResourcePool.ofList (sampled.eventTrace path.1 ++ copied.eventTrace path.2) ≤ _
  rw [ResourcePool.ofList_append]
  exact add_le_add (sampleBody_pool_le (storage base N) (emptyStorage base noQuantum N) N
    (storageModulus base N modulus) (Batch.parameter base N) path.1)
    (Batch.copy_pool base noQuantum N 0 path.2).le

private lemma batchReuse_pool (index : Fin 16)
    (path : (batchReusedSample base noQuantum N modulus index).Path) :
    (batchReusedSample base noQuantum N modulus index).resourcePool path ≤ copiedReusePool N := by
  let reset := resetBank (storage base N) (emptyStorage base noQuantum N) N
  let sampled := observation base noQuantum N modulus
  let copied := Batch.copy base noQuantum N index
  change ResourcePool.ofList
    ((reset.eventTrace path.1.1 ++ sampled.eventTrace path.1.2) ++ copied.eventTrace path.2) ≤ _
  rw [ResourcePool.ofList_append, ResourcePool.ofList_append]
  exact add_le_add
    (add_le_add (declaredReuse_reset_resourcePool_le
      (storage base N) (emptyStorage base noQuantum N) N path.1.1)
      (sampleBody_pool_le (storage base N) (emptyStorage base noQuantum N) N
        (storageModulus base N modulus) (Batch.parameter base N) path.1.2))
    (Batch.copy_pool base noQuantum N index path.2).le

/-- The complete first sampling path meets the physical native-coordinate budget. -/
lemma initialSampling_pool_le (path : (initialSampleBatch base noQuantum N modulus).Path) :
    (initialSampleBatch base noQuantum N modulus).resourcePool path ≤
      initialSamplingEventBudget N := by
  let setup := batchSetup base noQuantum N modulus
  let head := batchFirstSample base noQuantum N modulus
  let reuse := fun index : Fin 15 => batchReusedSample base noQuantum N modulus index.succ
  let tail := Circuit.forRange 15 reuse
  have later := Circuit.forRange_pool_le 15 reuse (copiedReusePool N)
    (fun index => batchReuse_pool base noQuantum N modulus index.succ) path.2.2
  change ResourcePool.ofList (setup.eventTrace path.1 ++
    (head.eventTrace path.2.1 ++ tail.eventTrace path.2.2)) ≤ _
  rw [ResourcePool.ofList_append, ResourcePool.ofList_append]
  exact add_le_add (batchSetup_pool base noQuantum N modulus path.1)
    (add_le_add (batchFirst_pool base noQuantum N modulus path.2.1) later)

/-- The complete same-bank redraw path meets the physical native-coordinate budget. -/
lemma laterSampling_pool_le (path : (laterSampleBatch base noQuantum N modulus).Path) :
    (laterSampleBatch base noQuantum N modulus).resourcePool path ≤ laterSamplingEventBudget N := by
  let setup := batchRedraw base noQuantum N modulus
  let reuse := batchReusedSample base noQuantum N modulus
  let tail := laterObservations base noQuantum N modulus
  have later := Circuit.forRange_pool_le 16 reuse (copiedReusePool N)
    (batchReuse_pool base noQuantum N modulus) path.2
  change ResourcePool.ofList (setup.eventTrace path.1 ++ tail.eventTrace path.2) ≤ _
  rw [ResourcePool.ofList_append]
  exact add_le_add (batchRedraw_pool base noQuantum N modulus path.1) later

private lemma batchSetup_depth (duration : Resource.Event (model N) → Nat)
    (path : (batchSetup base noQuantum N modulus).Path) :
    (batchSetup base noQuantum N modulus).depth duration path ≤
      ResourcePool.weightedCount duration (drawPool N) + preparationDuration N duration := by
  let source := batchSource base N modulus
  have sourceDepth := Circuit.depth_le_weightedCount_of_pool_le source duration
    (drawPool N) path.1 (batchSource_pool base N modulus path.1)
  have slots := Batch.slots_depth (execution := model N) (sourceCtx base N) N duration path.2.1
  have allocated := Batch.allocate_depth base noQuantum N duration path.2.2.2
  have prepared := declaredSample_prepare_depth (storage base N) (emptyStorage base noQuantum N)
    N duration path.2.2.1
  change source.depth duration path.1 +
    ((Native.Batch.Slots.allocate (model := model N) (sourceCtx base N) N).depth duration path.2.1 +
      ((prepare (storage base N) (emptyStorage base noQuantum N) N).depth duration path.2.2.1 +
        (allocate (storage base N) (emptyStorage base noQuantum N) N).depth
          duration path.2.2.2)) ≤ _
  rw [slots, allocated, prepared, Nat.add_zero, Nat.zero_add]
  exact Nat.add_le_add_right sourceDepth _

private lemma batchFirst_depth (duration : Resource.Event (model N) → Nat)
    (path : (batchFirstSample base noQuantum N modulus).Path) :
    (batchFirstSample base noQuantum N modulus).depth duration path ≤
      copiedObservationDepth N duration := by
  change (observation base noQuantum N modulus).depth duration path.1 +
    duration (Batch.copyEvent N) ≤ _
  exact Nat.add_le_add_right (sampleBody_depth_le (storage base N)
    (emptyStorage base noQuantum N) N (storageModulus base N modulus)
    (Batch.parameter base N) duration path.1) _

private lemma batchReuse_depth (duration : Resource.Event (model N) → Nat) (index : Fin 16)
    (path : (batchReusedSample base noQuantum N modulus index).Path) :
    (batchReusedSample base noQuantum N modulus index).depth duration path ≤
      copiedReuseDepth N duration := by
  change ((resetBank (storage base N) (emptyStorage base noQuantum N) N).depth
    duration path.1.1 + (observation base noQuantum N modulus).depth duration path.1.2) +
      duration (Batch.copyEvent N) ≤ _
  exact Nat.add_le_add_right
    (Nat.add_le_add
      (declaredReuse_reset_depth_le (storage base N) (emptyStorage base noQuantum N)
        N duration path.1.1)
      (sampleBody_depth_le (storage base N) (emptyStorage base noQuantum N)
        N (storageModulus base N modulus) (Batch.parameter base N) duration path.1.2)) _

/-- Every real initial path meets the native dependency bound. -/
lemma initialSampling_depth_le (duration : Resource.Event (model N) → Nat)
    (path : (initialSampleBatch base noQuantum N modulus).Path) :
    (initialSampleBatch base noQuantum N modulus).depth duration path ≤
      initialSamplingDepthBudget N duration := by
  let setup := batchSetup base noQuantum N modulus
  let head := batchFirstSample base noQuantum N modulus
  let reuse := fun index : Fin 15 => batchReusedSample base noQuantum N modulus index.succ
  let tail := Circuit.forRange 15 reuse
  have later := Circuit.forRange_depth_le_sum 15 reuse duration
    (fun _ => copiedReuseDepth N duration)
    (fun index => batchReuse_depth base noQuantum N modulus duration index.succ) path.2.2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at later
  change setup.depth duration path.1 +
    (head.depth duration path.2.1 + tail.depth duration path.2.2) ≤ _
  exact Nat.add_le_add (batchSetup_depth base noQuantum N modulus duration path.1)
    (Nat.add_le_add (batchFirst_depth base noQuantum N modulus duration path.2.1) later)

/-- Every real reuse path meets the native dependency bound on the same bank. -/
lemma laterSampling_depth_le (duration : Resource.Event (model N) → Nat)
    (path : (laterSampleBatch base noQuantum N modulus).Path) :
    (laterSampleBatch base noQuantum N modulus).depth duration path ≤
      laterSamplingDepthBudget N duration := by
  let setup := batchRedraw base noQuantum N modulus
  let reuse := batchReusedSample base noQuantum N modulus
  let tail := laterObservations base noQuantum N modulus
  have earlier := Circuit.depth_le_weightedCount_of_pool_le setup duration (drawPool N) path.1
    (batchRedraw_pool base noQuantum N modulus path.1)
  have later := Circuit.forRange_depth_le_sum 16 reuse duration
    (fun _ => copiedReuseDepth N duration)
    (batchReuse_depth base noQuantum N modulus duration) path.2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at later
  change setup.depth duration path.1 + tail.depth duration path.2 ≤ _
  exact Nat.add_le_add earlier later

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
