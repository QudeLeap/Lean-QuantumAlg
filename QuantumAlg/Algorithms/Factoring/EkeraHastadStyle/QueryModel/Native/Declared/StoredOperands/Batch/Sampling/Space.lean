/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source.Space
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Observation.Space
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Sampling.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Space.Context
import all QuantumAlg.Core.Execution.Measurement.Cells.Bounds

/-! # Exact preserved bank and a maximum of actual sequential scratch scopes -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

/-- Every paid operand cell can reuse the scratch of the original serial source and reset. -/
def samplingScratch (N : Nat) : SpacePool .quantum :=
  SpacePool.max (Batch.scratchSpace N) (observationScratchSpace N)

private lemma drawSpace_le (N : Nat) :
    ShorStyle.Canonical.Sampler.Program.additionalSpace .quantum (modulusBits N) ≤
      samplingScratch N :=
  (SpacePool.le_max_left _ (resetSpace N)).trans (SpacePool.le_max_left _ _)

private lemma observationsSpace_le (N : Nat) :
    reusedObservationScratch N ≤ samplingScratch N := by
  apply SpacePool.max_le
  · exact (SpacePool.le_max_right
      (ShorStyle.Canonical.Sampler.Program.additionalSpace .quantum (modulusBits N)) _).trans
      (SpacePool.le_max_left (Batch.scratchSpace N) (observationScratchSpace N))
  · exact SpacePool.le_max_right _ _

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))

private abbrev samplingResidentCap : SpacePool .quantum :=
  (Batch.context base noQuantum N).residentSpace + samplingScratch N

private lemma fixed_resident_le :
    (Batch.context base noQuantum N).residentSpace ≤ samplingResidentCap base noQuantum N :=
  le_add_of_nonneg_right zero_le

private lemma initialPhysical_resident_le
    (first : (Declared.prepare (storage base N) (emptyStorage base noQuantum N) N).Path)
    (second : (Declared.allocate (storage base N) (emptyStorage base noQuantum N) N).Path) :
    (Declared.prepare (storage base N) (emptyStorage base noQuantum N) N).peakResidentSpace first ≤
        (Batch.context base noQuantum N).residentSpace ∧
      (Declared.allocate (storage base N) (emptyStorage base noQuantum N) N).peakResidentSpace
        second ≤ (Batch.context base noQuantum N).residentSpace := by
  let reserved := storage base N
  let empty := emptyStorage base noQuantum N
  let bank := Native.bankContext reserved empty N
  let context := Batch.context base noQuantum N
  let measured := MeasurementCells.allocate (model := model N) bank 2 (measurementBits N)
  let allocated := Native.cellsContext reserved empty N
  let result := Circuit.retain (model := model N) allocated allocated.canonicalFreshKey
    (.bits (measurementBits N)) allocated.canonicalFreshKey_fresh
  have measuredSpace : allocated.residentSpace ≤ context.residentSpace := by
    change allocated.residentSpace ≤
      (allocated.addRetained allocated.canonicalFreshKey (.bits (measurementBits N))
        allocated.canonicalFreshKey_fresh).residentSpace
    rw [RuntimeCtx.residentSpace_addRetained]
    exact le_add_of_nonneg_left zero_le
  have bankSpace : bank.residentSpace ≤ context.residentSpace :=
    (MeasurementCells.context_residentSpace_mono bank 2
      (Nat.zero_le (measurementBits N))).trans measuredSpace
  have reservedSpace := Batch.storage_resident_le base noQuantum N
  constructor
  · change SpacePool.max reserved.residentSpace (SpacePool.max bank.residentSpace 0) ≤ _
    rw [SpacePool.max_zero]
    exact SpacePool.max_le reservedSpace bankSpace
  · have reads := MeasurementCells.allocate_peakResidentSpace (model := model N)
      bank 2 (measurementBits N) second.1
    have retained : result.peakResidentSpace second.2 = context.residentSpace :=
      Circuit.peakResidentSpace_retain _ _ _ _
    exact (Circuit.peakResidentSpace_seq measured result second).le.trans
      (SpacePool.max_le (reads.trans measuredSpace) retained.le)

private lemma batchSetup_resident_le (path : (batchSetup base noQuantum N modulus).Path) :
    (batchSetup base noQuantum N modulus).peakResidentSpace path ≤
      samplingResidentCap base noQuantum N := by
  let sampleCtx := sourceCtx base N
  let allocated := ShorStyle.Canonical.Sampler.Retained.allocation (model := model N) base N
  let drawn := StoredSource.draw (paidOracle N) N (retainedModulus base N modulus)
    (ShorStyle.Canonical.Sampler.Retained.parameterRef base N)
    (ShorStyle.Canonical.Sampler.Retained.sampleRef base N)
  let slots := Native.Batch.Slots.allocate (model := model N) sampleCtx N
  let prepared := Declared.prepare (storage base N) (emptyStorage base noQuantum N) N
  let measured := Declared.allocate (storage base N) (emptyStorage base noQuantum N) N
  have occupied := ShorStyle.Canonical.Sampler.Retained.samplerRetained_allocation_resident_le
    (model := model N) base N path.1.1
  have drawBound := StoredSource.draw_resident_le (paidOracle N) N (retainedModulus base N modulus)
    (ShorStyle.Canonical.Sampler.Retained.parameterRef base N)
    (ShorStyle.Canonical.Sampler.Retained.sampleRef base N) path.1.2
  have sourceFrame := Batch.source_resident_le base noQuantum N
  have reserve := fixed_resident_le base noQuantum N
  have source := (Circuit.peakResidentSpace_seq allocated drawn path.1).le.trans
    (SpacePool.max_le (occupied.trans (sourceFrame.trans reserve))
      (drawBound.trans (add_le_add sourceFrame (drawSpace_le N))))
  have slotsBound := (Batch.slots_peak_resident (execution := model N)
    sampleCtx N path.2.1).trans ((Batch.storage_resident_le base noQuantum N).trans reserve)
  have physical := initialPhysical_resident_le base noQuantum N path.2.2.1 path.2.2.2
  have bank := (Circuit.peakResidentSpace_seq prepared measured path.2.2).le.trans
    (SpacePool.max_le (physical.1.trans reserve) (physical.2.trans reserve))
  have retained := (Circuit.peakResidentSpace_seq slots (prepared.seq measured) path.2).le.trans
    (SpacePool.max_le slotsBound bank)
  exact (Circuit.peakResidentSpace_seq (allocated.seq drawn) (slots.seq (prepared.seq measured))
    path).le.trans (SpacePool.max_le source retained)

private lemma batchFirst_resident_le
    (path : (batchFirstSample base noQuantum N modulus).Path) :
    (batchFirstSample base noQuantum N modulus).peakResidentSpace path ≤
      samplingResidentCap base noQuantum N := by
  let sampled := observation base noQuantum N modulus
  let copied := Batch.copy base noQuantum N 0
  have sampleBound := sampleBody_resident_le (storage base N) (emptyStorage base noQuantum N) N
    (storageModulus base N modulus) (Batch.parameter base N) path.1
  have scratch := SpacePool.le_max_right (Batch.scratchSpace N) (observationScratchSpace N)
  have sampledBound := sampleBound.trans ((add_comm _ _).le.trans (add_le_add le_rfl scratch))
  have copiedBound := (Batch.copy_resident base noQuantum N 0 path.2).trans_le
    (fixed_resident_le base noQuantum N)
  exact (Circuit.peakResidentSpace_seq sampled copied path).le.trans
    (SpacePool.max_le sampledBound copiedBound)

private lemma batchReuse_resident_le (index : Fin 16)
    (path : (batchReusedSample base noQuantum N modulus index).Path) :
    (batchReusedSample base noQuantum N modulus index).peakResidentSpace path ≤
      samplingResidentCap base noQuantum N := by
  let sampled := reusedCode (storage base N) (emptyStorage base noQuantum N) N
    (storageModulus base N modulus) (Batch.parameter base N)
  let copied := Batch.copy base noQuantum N index
  have sampleBound := reusedCode_resident_le (storage base N) (emptyStorage base noQuantum N) N
    (storageModulus base N modulus) (Batch.parameter base N) path.1
  have sampledBound := sampleBound.trans
    ((add_comm _ _).le.trans (add_le_add le_rfl (observationsSpace_le N)))
  have copiedBound := (Batch.copy_resident base noQuantum N index path.2).trans_le
    (fixed_resident_le base noQuantum N)
  exact (Circuit.peakResidentSpace_seq sampled copied path).le.trans
    (SpacePool.max_le sampledBound copiedBound)

/-- The complete first sampling batch shares a single fixed resident cap. -/
lemma initialSampling_resident_le (path : (initialSampleBatch base noQuantum N modulus).Path) :
    (initialSampleBatch base noQuantum N modulus).peakResidentSpace path ≤
      samplingResidentCap base noQuantum N := by
  let setup := batchSetup base noQuantum N modulus
  let head := batchFirstSample base noQuantum N modulus
  let repeated := fun index : Fin 15 => batchReusedSample base noQuantum N modulus index.succ
  let tail := Circuit.forRange 15 repeated
  have remainder := Circuit.forRange_resident_le 15 repeated (samplingResidentCap base noQuantum N)
    (fixed_resident_le base noQuantum N) (fun index =>
      batchReuse_resident_le base noQuantum N modulus index.succ) path.2.2
  have observed := (Circuit.peakResidentSpace_seq head tail path.2).le.trans
    (SpacePool.max_le (batchFirst_resident_le base noQuantum N modulus path.2.1) remainder)
  exact (Circuit.peakResidentSpace_seq setup (head.seq tail) path).le.trans
    (SpacePool.max_le (batchSetup_resident_le base noQuantum N modulus path.1) observed)

/-- Later redraw and original same-bank reuse also fit the fixed resident cap. -/
lemma laterSampling_resident_le (path : (laterSampleBatch base noQuantum N modulus).Path) :
    (laterSampleBatch base noQuantum N modulus).peakResidentSpace path ≤
      samplingResidentCap base noQuantum N := by
  let redraw := batchRedraw base noQuantum N modulus
  let repeated := batchReusedSample base noQuantum N modulus
  let tail := laterObservations base noQuantum N modulus
  have first := (StoredSource.draw_resident_le (paidOracle N) N
    (bankModulus base noQuantum N modulus) (Batch.parameterRef base noQuantum N)
    (Batch.sourceRef base noQuantum N) path.1).trans
      (add_le_add le_rfl (drawSpace_le N))
  have later := Circuit.forRange_resident_le 16 repeated (samplingResidentCap base noQuantum N)
    (fixed_resident_le base noQuantum N) (batchReuse_resident_le base noQuantum N modulus) path.2
  exact (Circuit.peakResidentSpace_seq redraw tail path).le.trans (SpacePool.max_le first later)

private abbrev samplingAuxiliaryCap : SpacePool .quantum :=
  (Batch.context base noQuantum N).auxiliarySpace + samplingScratch N

private lemma fixed_auxiliary_le :
    (Batch.context base noQuantum N).auxiliarySpace ≤ samplingAuxiliaryCap base noQuantum N :=
  le_add_of_nonneg_right zero_le

private lemma initialPhysical_auxiliary_le
    (first : (Declared.prepare (storage base N) (emptyStorage base noQuantum N) N).Path)
    (second : (Declared.allocate (storage base N) (emptyStorage base noQuantum N) N).Path) :
    (Declared.prepare (storage base N) (emptyStorage base noQuantum N) N).peakAuxiliarySpace first ≤
        (Batch.context base noQuantum N).auxiliarySpace ∧
      (Declared.allocate (storage base N) (emptyStorage base noQuantum N) N).peakAuxiliarySpace
        second ≤ (Batch.context base noQuantum N).auxiliarySpace := by
  let reserved := storage base N
  let empty := emptyStorage base noQuantum N
  let bank := Native.bankContext reserved empty N
  let context := Batch.context base noQuantum N
  let measured := MeasurementCells.allocate (model := model N) bank 2 (measurementBits N)
  let allocated := Native.cellsContext reserved empty N
  let result := Circuit.retain (model := model N) allocated allocated.canonicalFreshKey
    (.bits (measurementBits N)) allocated.canonicalFreshKey_fresh
  have measuredSpace : allocated.auxiliarySpace ≤ context.auxiliarySpace := by
    change allocated.auxiliarySpace ≤
      (allocated.addRetained allocated.canonicalFreshKey (.bits (measurementBits N))
        allocated.canonicalFreshKey_fresh).auxiliarySpace
    rw [RuntimeCtx.auxiliarySpace_addRetained]
    exact le_add_of_nonneg_left zero_le
  have bankSpace : bank.auxiliarySpace ≤ context.auxiliarySpace :=
    (MeasurementCells.context_auxiliarySpace_mono bank 2
      (Nat.zero_le (measurementBits N))).trans measuredSpace
  have reservedSpace := Batch.storage_auxiliary_le base noQuantum N
  constructor
  · change SpacePool.max reserved.auxiliarySpace (SpacePool.max bank.auxiliarySpace 0) ≤ _
    rw [SpacePool.max_zero]
    exact SpacePool.max_le reservedSpace bankSpace
  · have reads := MeasurementCells.allocate_peakAuxiliarySpace (model := model N)
      bank 2 (measurementBits N) second.1
    have retained : result.peakAuxiliarySpace second.2 = context.auxiliarySpace :=
      Circuit.peakAuxiliarySpace_retain _ _ _ _
    exact (Circuit.peakAuxiliarySpace_seq measured result second).le.trans
      (SpacePool.max_le (reads.trans measuredSpace) retained.le)

private lemma batchSetup_auxiliary_le (path : (batchSetup base noQuantum N modulus).Path) :
    (batchSetup base noQuantum N modulus).peakAuxiliarySpace path ≤
      samplingAuxiliaryCap base noQuantum N := by
  let sampleCtx := sourceCtx base N
  let allocated := ShorStyle.Canonical.Sampler.Retained.allocation (model := model N) base N
  let drawn := StoredSource.draw (paidOracle N) N (retainedModulus base N modulus)
    (ShorStyle.Canonical.Sampler.Retained.parameterRef base N)
    (ShorStyle.Canonical.Sampler.Retained.sampleRef base N)
  let slots := Native.Batch.Slots.allocate (model := model N) sampleCtx N
  let prepared := Declared.prepare (storage base N) (emptyStorage base noQuantum N) N
  let measured := Declared.allocate (storage base N) (emptyStorage base noQuantum N) N
  have occupied := ShorStyle.Canonical.Sampler.Retained.samplerRetained_allocation_auxiliary_le
    (model := model N) base N path.1.1
  have drawBound := StoredSource.draw_auxiliary_le (paidOracle N) N (retainedModulus base N modulus)
    (ShorStyle.Canonical.Sampler.Retained.parameterRef base N)
    (ShorStyle.Canonical.Sampler.Retained.sampleRef base N) path.1.2
  have sourceFrame := Batch.source_auxiliary_le base noQuantum N
  have reserve := fixed_auxiliary_le base noQuantum N
  have source := (Circuit.peakAuxiliarySpace_seq allocated drawn path.1).le.trans
    (SpacePool.max_le (occupied.trans (sourceFrame.trans reserve))
      (drawBound.trans (add_le_add sourceFrame (drawSpace_le N))))
  have slotsBound := (Batch.slots_peak_auxiliary (execution := model N)
    sampleCtx N path.2.1).trans ((Batch.storage_auxiliary_le base noQuantum N).trans reserve)
  have physical := initialPhysical_auxiliary_le base noQuantum N path.2.2.1 path.2.2.2
  have bank := (Circuit.peakAuxiliarySpace_seq prepared measured path.2.2).le.trans
    (SpacePool.max_le (physical.1.trans reserve) (physical.2.trans reserve))
  have retained := (Circuit.peakAuxiliarySpace_seq slots (prepared.seq measured) path.2).le.trans
    (SpacePool.max_le slotsBound bank)
  exact (Circuit.peakAuxiliarySpace_seq (allocated.seq drawn) (slots.seq (prepared.seq measured))
    path).le.trans (SpacePool.max_le source retained)

private lemma batchFirst_auxiliary_le
    (path : (batchFirstSample base noQuantum N modulus).Path) :
    (batchFirstSample base noQuantum N modulus).peakAuxiliarySpace path ≤
      samplingAuxiliaryCap base noQuantum N := by
  let sampled := observation base noQuantum N modulus
  let copied := Batch.copy base noQuantum N 0
  have sampleBound := sampleBody_auxiliary_le (storage base N) (emptyStorage base noQuantum N) N
    (storageModulus base N modulus) (Batch.parameter base N) path.1
  have scratch := SpacePool.le_max_right (Batch.scratchSpace N) (observationScratchSpace N)
  have sampledBound := sampleBound.trans ((add_comm _ _).le.trans (add_le_add le_rfl scratch))
  have copiedBound := (Batch.copy_auxiliary base noQuantum N 0 path.2).trans_le
    (fixed_auxiliary_le base noQuantum N)
  exact (Circuit.peakAuxiliarySpace_seq sampled copied path).le.trans
    (SpacePool.max_le sampledBound copiedBound)

private lemma batchReuse_auxiliary_le (index : Fin 16)
    (path : (batchReusedSample base noQuantum N modulus index).Path) :
    (batchReusedSample base noQuantum N modulus index).peakAuxiliarySpace path ≤
      samplingAuxiliaryCap base noQuantum N := by
  let sampled := reusedCode (storage base N) (emptyStorage base noQuantum N) N
    (storageModulus base N modulus) (Batch.parameter base N)
  let copied := Batch.copy base noQuantum N index
  have sampleBound := reusedCode_auxiliary_le (storage base N) (emptyStorage base noQuantum N) N
    (storageModulus base N modulus) (Batch.parameter base N) path.1
  have sampledBound := sampleBound.trans
    ((add_comm _ _).le.trans (add_le_add le_rfl (observationsSpace_le N)))
  have copiedBound := (Batch.copy_auxiliary base noQuantum N index path.2).trans_le
    (fixed_auxiliary_le base noQuantum N)
  exact (Circuit.peakAuxiliarySpace_seq sampled copied path).le.trans
    (SpacePool.max_le sampledBound copiedBound)

/-- The complete first sampling batch shares a single fixed auxiliary cap. -/
lemma initialSampling_auxiliary_le (path : (initialSampleBatch base noQuantum N modulus).Path) :
    (initialSampleBatch base noQuantum N modulus).peakAuxiliarySpace path ≤
      samplingAuxiliaryCap base noQuantum N := by
  let setup := batchSetup base noQuantum N modulus
  let head := batchFirstSample base noQuantum N modulus
  let repeated := fun index : Fin 15 => batchReusedSample base noQuantum N modulus index.succ
  let tail := Circuit.forRange 15 repeated
  have remainder := Circuit.forRange_auxiliary_le 15 repeated
    (samplingAuxiliaryCap base noQuantum N)
    (fixed_auxiliary_le base noQuantum N) (fun index =>
      batchReuse_auxiliary_le base noQuantum N modulus index.succ) path.2.2
  have observed := (Circuit.peakAuxiliarySpace_seq head tail path.2).le.trans
    (SpacePool.max_le (batchFirst_auxiliary_le base noQuantum N modulus path.2.1) remainder)
  exact (Circuit.peakAuxiliarySpace_seq setup (head.seq tail) path).le.trans
    (SpacePool.max_le (batchSetup_auxiliary_le base noQuantum N modulus path.1) observed)

/-- Later redraw and original same-bank reuse also fit the fixed auxiliary cap. -/
lemma laterSampling_auxiliary_le (path : (laterSampleBatch base noQuantum N modulus).Path) :
    (laterSampleBatch base noQuantum N modulus).peakAuxiliarySpace path ≤
      samplingAuxiliaryCap base noQuantum N := by
  let redraw := batchRedraw base noQuantum N modulus
  let repeated := batchReusedSample base noQuantum N modulus
  let tail := laterObservations base noQuantum N modulus
  have first := (StoredSource.draw_auxiliary_le (paidOracle N) N
    (bankModulus base noQuantum N modulus) (Batch.parameterRef base noQuantum N)
    (Batch.sourceRef base noQuantum N) path.1).trans
      (add_le_add le_rfl (drawSpace_le N))
  have later := Circuit.forRange_auxiliary_le 16 repeated (samplingAuxiliaryCap base noQuantum N)
    (fixed_auxiliary_le base noQuantum N) (batchReuse_auxiliary_le base noQuantum N modulus) path.2
  exact (Circuit.peakAuxiliarySpace_seq redraw tail path).le.trans (SpacePool.max_le first later)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
