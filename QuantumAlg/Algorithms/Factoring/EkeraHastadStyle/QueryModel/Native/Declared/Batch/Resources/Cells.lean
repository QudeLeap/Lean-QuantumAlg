/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Cells
import all QuantumAlg.Core.Execution.Trace.Boundary
import all QuantumAlg.Core.Execution.Measurement.Cells.Bounds

/-! # Fixed retained and measured cells and the actual sample pack -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Batch

open Execution

noncomputable section

variable {N : Nat}

/-- One extra paid pack writes the measured exponent cells into their persistent sample slot. -/
def copyEvent (N : Nat) : Resource.Event (model N) :=
  .classicalOperation (.nominalEncoding (.packFiniteBits (measurementBits N)))

private lemma samples_trace {execution : ExecutionModel} (ctx : RuntimeCtx execution.kind)
    (width count : Nat)
    (path : (Native.Batch.Slots.allocateSamples (model := execution) ctx width count).Path) :
    (Native.Batch.Slots.allocateSamples (model := execution) ctx width count).eventTrace path =
      [] := by
  induction count with
  | zero => rfl
  | succ count ih =>
      change (Native.Batch.Slots.allocateSamples (model := execution) ctx width count).eventTrace
        path.1 ++ [] = []
      rw [ih]
      rfl

private lemma slots_trace {execution : ExecutionModel} (ctx : RuntimeCtx execution.kind)
    (N : Nat) (path : (Native.Batch.Slots.allocate (model := execution) ctx N).Path) :
    (Native.Batch.Slots.allocate (model := execution) ctx N).eventTrace path = [] := by
  change (Native.Batch.Slots.allocateSamples (model := execution)
    ctx (measurementBits N) 16).eventTrace path.1 ++ [] = []
  rw [samples_trace]
  rfl

private lemma samples_depth {execution : ExecutionModel} (ctx : RuntimeCtx execution.kind)
    (width count : Nat) (duration : Resource.Event execution → Nat)
    (path : (Native.Batch.Slots.allocateSamples (model := execution) ctx width count).Path) :
    (Native.Batch.Slots.allocateSamples (model := execution) ctx width count).depth duration path =
      0 := by
  induction count with
  | zero => rfl
  | succ count ih =>
      change (Native.Batch.Slots.allocateSamples (model := execution) ctx width count).depth
        duration path.1 + 0 = 0
      rw [ih, Nat.zero_add]

private lemma slots_depth {execution : ExecutionModel} (ctx : RuntimeCtx execution.kind)
    (N : Nat) (duration : Resource.Event execution → Nat)
    (path : (Native.Batch.Slots.allocate (model := execution) ctx N).Path) :
    (Native.Batch.Slots.allocate (model := execution) ctx N).depth duration path = 0 := by
  change (Native.Batch.Slots.allocateSamples (model := execution)
    ctx (measurementBits N) 16).depth duration path.1 + 0 = 0
  rw [samples_depth, Nat.zero_add]

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat)

private lemma allocate_trace
    (path : (Declared.allocate (storageContext base N)
      (storage_empty base noQuantum N) N).Path) :
    (Declared.allocate (storageContext base N)
      (storage_empty base noQuantum N) N).eventTrace path = [] := by
  change (MeasurementCells.allocate (model := model N)
    (Native.bankContext (storageContext base N) (storage_empty base noQuantum N) N)
    2 (measurementBits N)).eventTrace path.1 ++ [] = []
  rw [MeasurementCells.allocate_eventTrace]
  rfl

private lemma allocate_depth (duration : Resource.Event (model N) → Nat)
    (path : (Declared.allocate (storageContext base N)
      (storage_empty base noQuantum N) N).Path) :
    (Declared.allocate (storageContext base N)
      (storage_empty base noQuantum N) N).depth duration path = 0 := by
  change (MeasurementCells.allocate (model := model N)
    (Native.bankContext (storageContext base N) (storage_empty base noQuantum N) N)
    2 (measurementBits N)).depth duration path.1 + 0 = 0
  rw [MeasurementCells.allocate_depth, Nat.zero_add]

private lemma copy_pool (index : Fin 16)
    (path : (copy base noQuantum N index).Path) :
    (copy base noQuantum N index).resourcePool path =
      ResourcePool.singleton (copyEvent N) := rfl


end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Batch
