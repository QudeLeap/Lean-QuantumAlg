/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source.Size
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Observation.Size
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Recovery
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Size.Complete

/-!
# Independent stored sizes of both actual complete batches

The first batch counts the one real allocation. Both batches count all
sixteen observation entries, the original paid draw and the same native
recovery workspace and schedule.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

private abbrev paidDrawSize (N : Nat) : Nat := 96 * modulusBits N + 390

private abbrev copiedReuseSize (N : Nat) : Nat :=
  resetSizeLimit N + observationSizeLimit N + 4

private abbrev recoverySize (N : Nat) : Nat :=
  LatticeFixedBatchRecoveryMachine.runtimeRecoverySizeLimit N 14

/-- Width-only bound for the original prepared batch and actual factor recovery. -/
def initialBatchSizeLimit (N : Nat) : Nat :=
  paidDrawSize N + 2 * measurementBits N + 52 +
    observationSizeLimit N + 15 * copiedReuseSize N + recoverySize N

/-- Width-only bound for each later reuse of the original stored batch. -/
def reusedBatchSizeLimit (N : Nat) : Nat :=
  paidDrawSize N + 3 + 16 * copiedReuseSize N + recoverySize N

private lemma sampleSlots_size {ctx : RuntimeCtx .quantum} (N count : Nat) :
    (Native.Batch.Slots.allocateSamples (model := model N) ctx (measurementBits N) count).size =
      2 * count + 1 := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [Native.Batch.Slots.allocateSamples, Circuit.circuit_seq_size, Circuit.circuit_retain_size,
        ih]
      omega

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))

private lemma batchSource_size : (batchSource base N modulus).size = paidDrawSize N + 4 := by
  let allocated := ShorStyle.Canonical.Sampler.Retained.allocation (model := model N) base N
  let sample := ShorStyle.Canonical.Sampler.Retained.sampleRef base N
  let parameter := ShorStyle.Canonical.Sampler.Retained.parameterRef base N
  let draw := StoredSource.draw (paidOracle N) N (retainedModulus base N modulus) parameter sample
  have allocation : allocated.size = 3 := rfl
  have drawSize : draw.size = paidDrawSize N :=
    StoredSource.draw_size (paidOracle N) N (retainedModulus base N modulus) parameter sample
  calc
    _ = 1 + allocated.size + draw.size := Circuit.circuit_seq_size allocated draw
    _ = _ := by omega

private lemma batchSlots_size (ctx : RuntimeCtx .quantum) :
    (Native.Batch.Slots.allocate (model := model N) ctx N).size = 35 := by
  let samples := Native.Batch.Slots.allocateSamples (model := model N) ctx (measurementBits N) 16
  let sampleCtx := Native.Batch.Slots.samples ctx (measurementBits N) 16
  let factor := Circuit.retain (model := model N) sampleCtx sampleCtx.canonicalFreshKey
    (.option (.unsignedWord (modulusBits N))) sampleCtx.canonicalFreshKey_fresh
  have sampleSize : samples.size = 33 := sampleSlots_size (ctx := ctx) N 16
  have factorSize : factor.size = 1 := rfl
  calc
    _ = 1 + samples.size + factor.size := Circuit.circuit_seq_size samples factor
    _ = _ := by omega

private lemma physicalAllocation_size (ctx : RuntimeCtx .quantum) (empty : ctx.quantumWires = []) :
    (allocate ctx empty N).size = 2 * measurementBits N + 3 := by
  let bank := Native.bankContext ctx empty N
  let cells := Native.cellsContext ctx empty N
  let measured := MeasurementCells.allocate (model := model N) bank 2 (measurementBits N)
  let packed := Circuit.retain (model := model N) cells cells.canonicalFreshKey
    (.bits (measurementBits N)) cells.canonicalFreshKey_fresh
  have measuredSize : measured.size = 2 * measurementBits N + 1 :=
    MeasurementCells.allocate_size (model := model N) bank 2 (measurementBits N)
  have packedSize : packed.size = 1 := rfl
  calc
    _ = 1 + measured.size + packed.size := Circuit.circuit_seq_size measured packed
    _ = _ := by omega

private lemma batchSetup_size :
    (batchSetup base noQuantum N modulus).size = paidDrawSize N + 2 * measurementBits N + 46 := by
  let source := batchSource base N modulus
  let slots := Native.Batch.Slots.allocate (model := model N) (Batch.sourceContext base N) N
  let storage := Native.Batch.Slots.context (Batch.sourceContext base N) N
  let empty : storage.quantumWires = [] := Batch.storage_empty base noQuantum N
  let prepared := prepare storage empty N
  let readouts := allocate storage empty N
  have sourceSize : source.size = paidDrawSize N + 4 := batchSource_size base N modulus
  have slotSize : slots.size = 35 := batchSlots_size N (Batch.sourceContext base N)
  have preparedSize : prepared.size = 1 := rfl
  have readoutSize : readouts.size = 2 * measurementBits N + 3 :=
    physicalAllocation_size N storage empty
  have bankSize := Circuit.circuit_seq_size prepared readouts
  have slotsThenBank := Circuit.circuit_seq_size slots (prepared.seq readouts)
  calc
    _ = 1 + source.size + (slots.seq (prepared.seq readouts)).size :=
      Circuit.circuit_seq_size source (slots.seq (prepared.seq readouts))
    _ = 1 + source.size + (1 + slots.size + (1 + prepared.size + readouts.size)) :=
      congrArg (fun amount => 1 + source.size + amount)
        (slotsThenBank.trans (congrArg (fun amount => 1 + slots.size + amount) bankSize))
    _ = _ := by omega

private lemma batchReusedSample_size_le (index : Fin 16) :
    (batchReusedSample base noQuantum N modulus index).size ≤
      resetSizeLimit N + observationSizeLimit N + 3 := by
  let storage := Batch.storageContext base N
  let empty := Batch.storage_empty base noQuantum N
  let reused := reusedCode storage empty N (storageModulus base N modulus)
    (Batch.parameter base N)
  let copied :
      Circuit (model N) (Native.context storage empty N) (Native.context storage empty N) :=
    Batch.copy base noQuantum N index
  have observed : reused.size ≤ resetSizeLimit N + observationSizeLimit N + 1 :=
    reusedCode_size_le storage empty N (storageModulus base N modulus) (Batch.parameter base N)
  have copySize : copied.size = 1 := rfl
  calc
    _ = 1 + reused.size + copied.size := Circuit.circuit_seq_size reused copied
    _ ≤ _ := by omega

private lemma sampleRange_size_le (count : Nat) (indices : Fin count → Fin 16) :
    (Circuit.forRange count (fun index =>
      batchReusedSample base noQuantum N modulus (indices index))).size ≤
        1 + count * copiedReuseSize N :=
  Circuit.forRange_size_le count (resetSizeLimit N + observationSizeLimit N + 3) _
    (fun index => batchReusedSample_size_le base noQuantum N modulus (indices index))

private lemma batchFirstSample_size_le :
    (batchFirstSample base noQuantum N modulus).size ≤ observationSizeLimit N + 2 := by
  let storage := Batch.storageContext base N
  let empty := Batch.storage_empty base noQuantum N
  let sampled := sampleBody storage empty N (storageModulus base N modulus)
    (Batch.parameter base N)
  let copied :
      Circuit (model N) (Native.context storage empty N) (Native.context storage empty N) :=
    Batch.copy base noQuantum N 0
  have observed : sampled.size ≤ observationSizeLimit N :=
    sampleBody_size_le storage empty N (storageModulus base N modulus) (Batch.parameter base N)
  have copySize : copied.size = 1 := rfl
  calc
    _ = 1 + sampled.size + copied.size := Circuit.circuit_seq_size sampled copied
    _ ≤ _ := by omega

private lemma initialObservations_size_le : (initialObservations base noQuantum N modulus).size ≤
    observationSizeLimit N + 4 + 15 * copiedReuseSize N := by
  let first := batchFirstSample base noQuantum N modulus
  let tail := Circuit.forRange 15 fun index =>
    batchReusedSample base noQuantum N modulus index.succ
  have head : first.size ≤ observationSizeLimit N + 2 :=
    batchFirstSample_size_le base noQuantum N modulus
  have later : tail.size ≤ 1 + 15 * copiedReuseSize N :=
    sampleRange_size_le base noQuantum N modulus 15 Fin.succ
  calc
    _ = 1 + first.size + tail.size := Circuit.circuit_seq_size first tail
    _ ≤ _ := by omega

private lemma laterObservations_size_le :
    (laterObservations base noQuantum N modulus).size ≤ 1 + 16 * copiedReuseSize N :=
  sampleRange_size_le base noQuantum N modulus 16 id

private lemma batchRecovery_size_le :
    (batchRecover base noQuantum N modulus).size ≤ recoverySize N := by
  unfold batchRecover
  apply LatticeFixedBatchRecoveryMachine.batchWorkspaces_size_le
  intro _ _ top _ topTransport _ cells pairTransport _
  exact LatticeFixedBatchRecoveryMachine.runtimeRecoveryBody_size_le
    (bankModulus base noQuantum N modulus)
    (LatticeFixedBatchRecoveryMachine.bodyRefs (Batch.Recovery.parameter base noQuantum N)
      (Batch.Recovery.terminals base noQuantum N) (Batch.factorRef base noQuantum N)
      top topTransport cells pairTransport)

/-- The actual complete first batch meets the independent native syntax bound. -/
lemma initialBatch_size_le :
    (initialBatch base noQuantum N modulus).size ≤ initialBatchSizeLimit N := by
  let setup := batchSetup base noQuantum N modulus
  let observations := initialObservations base noQuantum N modulus
  let recovery := batchRecover base noQuantum N modulus
  have setupSize : setup.size = paidDrawSize N + 2 * measurementBits N + 46 :=
    batchSetup_size base noQuantum N modulus
  have observed : observations.size ≤ observationSizeLimit N + 4 + 15 * copiedReuseSize N :=
    initialObservations_size_le base noQuantum N modulus
  have recovered : recovery.size ≤ recoverySize N :=
    batchRecovery_size_le base noQuantum N modulus
  have sampler := Circuit.circuit_seq_size setup observations
  calc
    _ = 1 + (setup.seq observations).size + recovery.size :=
      Circuit.circuit_seq_size (setup.seq observations) recovery
    _ ≤ _ := by unfold initialBatchSizeLimit; omega

/-- The actual later batch retains the same fixed syntax regardless of sampled values. -/
lemma reusedBatch_size_le :
    (reusedBatch base noQuantum N modulus).size ≤ reusedBatchSizeLimit N := by
  let redraw := batchRedraw base noQuantum N modulus
  let observations := laterObservations base noQuantum N modulus
  let recovery := batchRecover base noQuantum N modulus
  have drawSize : redraw.size = paidDrawSize N :=
    StoredSource.draw_size (paidOracle N) N (bankModulus base noQuantum N modulus)
      (Batch.parameterRef base noQuantum N) (Batch.sourceRef base noQuantum N)
  have observed : observations.size ≤ 1 + 16 * copiedReuseSize N :=
    laterObservations_size_le base noQuantum N modulus
  have recovered : recovery.size ≤ recoverySize N :=
    batchRecovery_size_le base noQuantum N modulus
  have sampler := Circuit.circuit_seq_size redraw observations
  calc
    _ = 1 + (redraw.seq observations).size + recovery.size :=
      Circuit.circuit_seq_size (redraw.seq observations) recovery
    _ ≤ _ := by unfold reusedBatchSizeLimit; omega

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
