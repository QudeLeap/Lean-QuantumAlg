/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Batch.Slots
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Layout
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Program
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Program
import all
QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.StaticSize
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Reuse
import all
QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Reuse.Reset.Resources
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.PackedSample
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Program
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Range
import all QuantumAlg.Primitives.ZReset.Bank.Parallel.Size

/-! # Independent stored sizes of both original-width observation batches -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared

open Execution

noncomputable section

/-- The full measured member contains the original-width selection and the paid result write. -/
def observationBodySize (N : Nat) : Nat :=
  selectedSize N + 2 * measurementBits N + 4

/-- The stored reset includes all correction arms and their allocated scratch. -/
def originalResetSizeLimit (N : Nat) : Nat :=
  9 * ShortDLP.totalQubits (Native.parameters N) + 5

/-- The actual fixed-bank reset meets its independent stored syntax allowance. -/
lemma originalReset_size_le (base : RuntimeCtx .quantum)
    (noQuantum : base.quantumWires = []) (N : Nat) :
    (resetBank base noQuantum N).size ≤ originalResetSizeLimit N := by
  unfold resetBank
  rw [ZReset.BankParallel.code_size, context_width base noQuantum N]
  unfold originalResetSizeLimit
  split <;> omega

namespace Batch

private def copiedReuseSize (N : Nat) : Nat :=
  originalResetSizeLimit N + observationBodySize N + 3

/-- The first batch counts sampling, one allocation, the head and fifteen paid reuses. -/
def firstObservationBatchSize (N : Nat) : Nat :=
  100 * modulusBits N + 445 + 2 * measurementBits N +
    observationBodySize N + 15 * (copiedReuseSize N + 1)

/-- A later batch counts the actual redraw and all sixteen stored paid reuses. -/
def nextObservationBatchSize (N : Nat) : Nat :=
  100 * modulusBits N + 396 + 16 * (copiedReuseSize N + 1)

private lemma sampleSlots_size {ctx : RuntimeCtx .quantum} (N count : Nat) :
    (Native.Batch.Slots.allocateSamples (model := model N) ctx (measurementBits N) count).size =
      2 * count + 1 := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [Native.Batch.Slots.allocateSamples, Circuit.circuit_seq_size,
      Circuit.circuit_retain_size, ih]
    omega

private lemma batchSlots_size (N : Nat) (ctx : RuntimeCtx .quantum) :
    (Native.Batch.Slots.allocate (model := model N) ctx N).size = 35 := by
  let slots := Native.Batch.Slots.allocateSamples (model := model N) ctx (measurementBits N) 16
  let target := Native.Batch.Slots.samples ctx (measurementBits N) 16
  let factor := Circuit.retain (model := model N) target target.canonicalFreshKey
    (.option (.unsignedWord (modulusBits N))) target.canonicalFreshKey_fresh
  have slotSize : slots.size = 33 := sampleSlots_size N 16
  have factorSize : factor.size = 1 := rfl
  calc
    _ = 1 + slots.size + factor.size := Circuit.circuit_seq_size slots factor
    _ = _ := by omega

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)

private lemma copiedReuse_size_le (index : Fin 16) :
    (reusedSample base noQuantum N index).size ≤ copiedReuseSize N := by
  let storage := storageContext base N
  let empty := storage_empty base noQuantum N
  let reset := resetBank storage empty N
  let member := body storage empty N (parameter base N)
  let copied := copy base noQuantum N index
  have resetSize : reset.size ≤ originalResetSizeLimit N :=
    originalReset_size_le storage empty N
  have memberSize : member.size = observationBodySize N :=
    body_size storage empty N (parameter base N)
  have copySize : copied.size = 1 := rfl
  calc
    _ = 1 + (reset.seq member).size + copied.size :=
      Circuit.circuit_seq_size (reset.seq member) copied
    _ = 1 + (1 + reset.size + member.size) + copied.size :=
      congrArg (fun size => 1 + size + copied.size) (Circuit.circuit_seq_size reset member)
    _ ≤ _ := by unfold copiedReuseSize; omega

private lemma range_size_le (count : Nat) (indices : Fin count → Fin 16) :
    (Circuit.forRange count (fun index => reusedSample base noQuantum N (indices index))).size ≤
      1 + count * (copiedReuseSize N + 1) :=
  Circuit.forRange_size_le count (copiedReuseSize N) _
    (fun index => copiedReuse_size_le base noQuantum N (indices index))

private lemma firstBody_size_le :
    (firstBatch base noQuantum N).size ≤
      observationBodySize N + 4 + 15 * (copiedReuseSize N + 1) := by
  let member := body (storageContext base N) (storage_empty base noQuantum N) N (parameter base N)
  let copied := copy base noQuantum N 0
  let later := Circuit.forRange 15 (fun index => reusedSample base noQuantum N index.succ)
  have memberSize : member.size = observationBodySize N :=
    body_size (storageContext base N) (storage_empty base noQuantum N) N (parameter base N)
  have copySize : copied.size = 1 := rfl
  have laterSize : later.size ≤ 1 + 15 * (copiedReuseSize N + 1) :=
    range_size_le base noQuantum N 15 Fin.succ
  calc
    _ = 1 + (member.seq copied).size + later.size :=
      Circuit.circuit_seq_size (member.seq copied) later
    _ = 1 + (1 + member.size + copied.size) + later.size :=
      congrArg (fun size => 1 + size + later.size) (Circuit.circuit_seq_size member copied)
    _ ≤ _ := by omega

private lemma setup_size :
    (setup base noQuantum N).size = 100 * modulusBits N + 440 + 2 * measurementBits N := by
  let draw := ShorStyle.Canonical.Sampler.Retained.circuit (model := model N) base N
  let slots := Native.Batch.Slots.allocate (model := model N) (sourceContext base N) N
  let storage := storageContext base N
  let empty := storage_empty base noQuantum N
  let prepared := prepare storage empty N
  let allocated := allocate storage empty N
  have drawSize : draw.size = 100 * modulusBits N + 398 :=
    ShorStyle.Canonical.Sampler.Retained.run_codeSize (model := model N) base N
  have slotSize : slots.size = 35 := batchSlots_size N (sourceContext base N)
  have preparationSize : prepared.size = 1 := rfl
  have allocationSize : allocated.size = 2 * measurementBits N + 3 :=
    allocation_size storage empty N
  calc
    _ = 1 + draw.size + (slots.seq (prepared.seq allocated)).size :=
      Circuit.circuit_seq_size draw (slots.seq (prepared.seq allocated))
    _ = 1 + draw.size + (1 + slots.size + (1 + prepared.size + allocated.size)) :=
      congrArg (1 + draw.size + ·) ((Circuit.circuit_seq_size slots (prepared.seq allocated)).trans
        (congrArg (1 + slots.size + ·) (Circuit.circuit_seq_size prepared allocated)))
    _ = _ := by omega

private lemma redraw_size : (redraw base noQuantum N).size = 100 * modulusBits N + 394 := by
  let draw := ShorStyle.Canonical.Sampler.PackedSample.draw (model := model N) N
    (sourceRef base noQuantum N)
  let retag := ShorStyle.Canonical.Sampler.Program.circuit (model := model N) N
    (.storage (sourceRef base noQuantum N).toCStorageRef) (parameterRef base noQuantum N)
  have drawSize : draw.size = 2 := rfl
  have retagSize : retag.size = 100 * modulusBits N + 391 :=
    ShorStyle.Canonical.Sampler.Retained.program_size (model := model N)
      N (.storage (sourceRef base noQuantum N).toCStorageRef) (parameterRef base noQuantum N)
  calc
    _ = 1 + draw.size + retag.size := Circuit.circuit_seq_size draw retag
    _ = _ := by omega

/-- The independent allowance bounds every node of the actual first observation batch. -/
lemma firstObservationBatch_size_le :
    (code base noQuantum N).size ≤ firstObservationBatchSize N := by
  have initial := setup_size base noQuantum N
  have batch := firstBody_size_le base noQuantum N
  calc
    _ = 1 + (setup base noQuantum N).size + (firstBatch base noQuantum N).size :=
      Circuit.circuit_seq_size (setup base noQuantum N) (firstBatch base noQuantum N)
    _ ≤ _ := by unfold firstObservationBatchSize; omega

/-- The same syntax bound includes every stored arm and later sample. -/
lemma nextObservationBatch_size_le :
    (nextBatch base noQuantum N).size ≤ nextObservationBatchSize N := by
  let later := Circuit.forRange 16 (reusedSample base noQuantum N)
  have draw := redraw_size base noQuantum N
  have laterSize : later.size ≤ 1 + 16 * (copiedReuseSize N + 1) :=
    range_size_le base noQuantum N 16 id
  calc
    _ = 1 + (redraw base noQuantum N).size + later.size :=
      Circuit.circuit_seq_size (redraw base noQuantum N) later
    _ ≤ _ := by unfold nextObservationBatchSize; omega

end Batch

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared
