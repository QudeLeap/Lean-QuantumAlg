/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Cells
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.Sample.Budget
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Reuse.Reset.Resources
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.Space

/-! # Independent EH bank geometry and actual fixed retained cells -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Batch

open Execution

noncomputable section

/-- Every retained result representation and the sole original quantum bank are counted. -/
def retainedSpace (N : Nat) : SpacePool .quantum :=
  SpacePool.ofShape (.bits (measurementBits N)) +
    measurementBits N • SpacePool.ofShape (.finite 2) +
      SpacePool.ofQuantumLayout (Native.layout N) +
        (SpacePool.ofShape (.option (.unsignedWord (modulusBits N))) +
          16 • SpacePool.ofShape (.bits (measurementBits N)) +
            ShorStyle.Canonical.Sampler.Retained.resultSpace .quantum (modulusBits N))

/-- Sequential source computation and reset share the maximum of their actual scratch budgets. -/
def scratchSpace (N : Nat) : SpacePool .quantum :=
  SpacePool.max (ShorStyle.Canonical.Sampler.Program.additionalSpace .quantum (modulusBits N))
    (resetSpace N)

/-- A uniform first/later-batch allowance includes the fixed storage and live scratch maximum. -/
def additionalSpace (N : Nat) : SpacePool .quantum := retainedSpace N + scratchSpace N

private lemma samples_resident (ctx : RuntimeCtx .quantum) (width count : Nat) :
    (Native.Batch.Slots.samples ctx width count).residentSpace =
      count • SpacePool.ofShape (.bits width) + ctx.residentSpace := by
  induction count with
  | zero => simp only [Native.Batch.Slots.samples, zero_nsmul, zero_add]
  | succ count ih =>
      rw [Native.Batch.Slots.samples, RuntimeCtx.residentSpace_addRetained, ih, succ_nsmul]
      ac_rfl

private lemma slots_resident (ctx : RuntimeCtx .quantum) (N : Nat) :
    (Native.Batch.Slots.context ctx N).residentSpace =
      SpacePool.ofShape (.option (.unsignedWord (modulusBits N))) +
        16 • SpacePool.ofShape (.bits (measurementBits N)) + ctx.residentSpace := by
  rw [Native.Batch.Slots.context, RuntimeCtx.residentSpace_addRetained, samples_resident, add_assoc]

private lemma samples_peak_resident {execution : ExecutionModel}
    (ctx : RuntimeCtx execution.kind) (width count : Nat)
    (path : (Native.Batch.Slots.allocateSamples (model := execution) ctx width count).Path) :
    (Native.Batch.Slots.allocateSamples (model := execution) ctx width count).peakResidentSpace
        path ≤
      (Native.Batch.Slots.samples ctx width count).residentSpace := by
  induction count with
  | zero =>
      intro axis
      change max (ctx.residentSpace axis) 0 ≤ ctx.residentSpace axis
      omega
  | succ count ih =>
      refine (Circuit.peakResidentSpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
      · refine (ih path.1).trans ?_
        change (Native.Batch.Slots.samples ctx width count).residentSpace ≤
          SpacePool.ofShape (.bits width) +
            (Native.Batch.Slots.samples ctx width count).residentSpace
        exact fun axis => Nat.le_add_left _ _
      · intro axis
        change max ((Native.Batch.Slots.samples ctx width count).residentSpace axis)
          (max ((Native.Batch.Slots.samples ctx width (count + 1)).residentSpace axis) 0) ≤
            (Native.Batch.Slots.samples ctx width (count + 1)).residentSpace axis
        have growing : (Native.Batch.Slots.samples ctx width count).residentSpace axis ≤
            (Native.Batch.Slots.samples ctx width (count + 1)).residentSpace axis :=
          Nat.le_add_left _ _
        omega

private lemma slots_peak_resident {execution : ExecutionModel}
    (ctx : RuntimeCtx execution.kind) (N : Nat)
    (path : (Native.Batch.Slots.allocate (model := execution) ctx N).Path) :
    (Native.Batch.Slots.allocate (model := execution) ctx N).peakResidentSpace path ≤
      (Native.Batch.Slots.context ctx N).residentSpace := by
  refine (Circuit.peakResidentSpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · refine (samples_peak_resident (execution := execution)
      ctx (measurementBits N) 16 path.1).trans ?_
    exact fun axis => Nat.le_add_left _ _
  · intro axis
    change max ((Native.Batch.Slots.samples ctx (measurementBits N) 16).residentSpace axis)
      (max ((Native.Batch.Slots.context ctx N).residentSpace axis) 0) ≤
        (Native.Batch.Slots.context ctx N).residentSpace axis
    have growing : (Native.Batch.Slots.samples ctx (measurementBits N) 16).residentSpace axis ≤
        (Native.Batch.Slots.context ctx N).residentSpace axis := Nat.le_add_left _ _
    omega

private lemma samples_auxiliary (ctx : RuntimeCtx .quantum) (width count : Nat) :
    (Native.Batch.Slots.samples ctx width count).auxiliarySpace =
      count • SpacePool.ofShape (.bits width) + ctx.auxiliarySpace := by
  induction count with
  | zero => simp only [Native.Batch.Slots.samples, zero_nsmul, zero_add]
  | succ count ih =>
      rw [Native.Batch.Slots.samples, RuntimeCtx.auxiliarySpace_addRetained, ih, succ_nsmul]
      ac_rfl

private lemma slots_auxiliary (ctx : RuntimeCtx .quantum) (N : Nat) :
    (Native.Batch.Slots.context ctx N).auxiliarySpace =
      SpacePool.ofShape (.option (.unsignedWord (modulusBits N))) +
        16 • SpacePool.ofShape (.bits (measurementBits N)) + ctx.auxiliarySpace := by
  rw [Native.Batch.Slots.context, RuntimeCtx.auxiliarySpace_addRetained,
    samples_auxiliary, add_assoc]

private lemma samples_peak_auxiliary {execution : ExecutionModel}
    (ctx : RuntimeCtx execution.kind) (width count : Nat)
    (path : (Native.Batch.Slots.allocateSamples (model := execution) ctx width count).Path) :
    (Native.Batch.Slots.allocateSamples (model := execution) ctx width count).peakAuxiliarySpace
        path ≤
      (Native.Batch.Slots.samples ctx width count).auxiliarySpace := by
  induction count with
  | zero =>
      intro axis
      change max (ctx.auxiliarySpace axis) 0 ≤ ctx.auxiliarySpace axis
      omega
  | succ count ih =>
      refine (Circuit.peakAuxiliarySpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
      · refine (ih path.1).trans ?_
        change (Native.Batch.Slots.samples ctx width count).auxiliarySpace ≤
          SpacePool.ofShape (.bits width) +
            (Native.Batch.Slots.samples ctx width count).auxiliarySpace
        exact fun axis => Nat.le_add_left _ _
      · intro axis
        change max ((Native.Batch.Slots.samples ctx width count).auxiliarySpace axis)
          (max ((Native.Batch.Slots.samples ctx width (count + 1)).auxiliarySpace axis) 0) ≤
            (Native.Batch.Slots.samples ctx width (count + 1)).auxiliarySpace axis
        have growing : (Native.Batch.Slots.samples ctx width count).auxiliarySpace axis ≤
            (Native.Batch.Slots.samples ctx width (count + 1)).auxiliarySpace axis :=
          Nat.le_add_left _ _
        omega

private lemma slots_peak_auxiliary {execution : ExecutionModel}
    (ctx : RuntimeCtx execution.kind) (N : Nat)
    (path : (Native.Batch.Slots.allocate (model := execution) ctx N).Path) :
    (Native.Batch.Slots.allocate (model := execution) ctx N).peakAuxiliarySpace path ≤
      (Native.Batch.Slots.context ctx N).auxiliarySpace := by
  refine (Circuit.peakAuxiliarySpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · refine (samples_peak_auxiliary (execution := execution)
      ctx (measurementBits N) 16 path.1).trans ?_
    exact fun axis => Nat.le_add_left _ _
  · intro axis
    change max ((Native.Batch.Slots.samples ctx (measurementBits N) 16).auxiliarySpace axis)
      (max ((Native.Batch.Slots.context ctx N).auxiliarySpace axis) 0) ≤
        (Native.Batch.Slots.context ctx N).auxiliarySpace axis
    have growing : (Native.Batch.Slots.samples ctx (measurementBits N) 16).auxiliarySpace axis ≤
        (Native.Batch.Slots.context ctx N).auxiliarySpace axis := Nat.le_add_left _ _
    omega

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)

/-- The fixed batch context counts its exact resident capacity beside the original caller. -/
lemma declaredBatch_context_residentSpace :
    (context base noQuantum N).residentSpace = retainedSpace N + base.residentSpace := by
  change (Native.context (storageContext base N)
    (storage_empty base noQuantum N) N).residentSpace = _
  rw [declaredSample_context_residentSpace, storageContext, slots_resident, sourceContext,
    ShorStyle.Canonical.Sampler.Retained.samplerRetained_context_resident]
  unfold retainedSpace
  ac_rfl

private lemma storage_resident_le :
    (storageContext base N).residentSpace ≤ (context base noQuantum N).residentSpace := by
  change (storageContext base N).residentSpace ≤
    (Native.context (storageContext base N) (storage_empty base noQuantum N) N).residentSpace
  rw [declaredSample_context_residentSpace]
  exact fun axis => Nat.le_add_left _ _

private lemma source_resident_le :
    (sourceContext base N).residentSpace ≤ (context base noQuantum N).residentSpace := by
  refine (show (sourceContext base N).residentSpace ≤
    (storageContext base N).residentSpace from ?_).trans
    (storage_resident_le base noQuantum N)
  rw [storageContext, slots_resident]
  exact fun axis => Nat.le_add_left _ _

private lemma copy_resident (index : Fin 16)
    (path : (copy base noQuantum N index).Path) :
    (copy base noQuantum N index).peakResidentSpace path =
      (context base noQuantum N).residentSpace := by
  funext axis
  exact Nat.max_zero _

/-- The fixed batch context counts its exact auxiliary capacity beside the original caller. -/
lemma declaredBatch_context_auxiliarySpace :
    (context base noQuantum N).auxiliarySpace = retainedSpace N + base.auxiliarySpace := by
  change (Native.context (storageContext base N)
    (storage_empty base noQuantum N) N).auxiliarySpace = _
  rw [declaredSample_context_auxiliarySpace, storageContext, slots_auxiliary, sourceContext,
    ShorStyle.Canonical.Sampler.Retained.samplerRetained_context_auxiliary]
  unfold retainedSpace
  ac_rfl

private lemma storage_auxiliary_le :
    (storageContext base N).auxiliarySpace ≤ (context base noQuantum N).auxiliarySpace := by
  change (storageContext base N).auxiliarySpace ≤
    (Native.context (storageContext base N) (storage_empty base noQuantum N) N).auxiliarySpace
  rw [declaredSample_context_auxiliarySpace]
  exact fun axis => Nat.le_add_left _ _

private lemma source_auxiliary_le :
    (sourceContext base N).auxiliarySpace ≤ (context base noQuantum N).auxiliarySpace := by
  refine (show (sourceContext base N).auxiliarySpace ≤
    (storageContext base N).auxiliarySpace from ?_).trans
    (storage_auxiliary_le base noQuantum N)
  rw [storageContext, slots_auxiliary]
  exact fun axis => Nat.le_add_left _ _

private lemma copy_auxiliary (index : Fin 16)
    (path : (copy base noQuantum N index).Path) :
    (copy base noQuantum N index).peakAuxiliarySpace path =
      (context base noQuantum N).auxiliarySpace := by
  funext axis
  exact Nat.max_zero _


end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Batch
