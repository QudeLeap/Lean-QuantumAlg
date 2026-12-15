/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Program
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.Readouts
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Selected.Resources
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting
import all QuantumAlg.Core.Execution.Measurement.Cells.Bounds

/-!
# Resources of the declared short-DLP observation

The runtime parameter chooses one query from the fixed group-operation model.
These identities account for the selected physical circuit on the actual
execution path, with the active classical-operation model retained.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared

open Execution

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)

/-- The actual selected circuit meets the independent event ledger on all paths. -/
lemma selected_resourcePool (parameter : CInputRef base (ParameterShape N))
    (path : (selected base noQuantum N parameter).Path) :
    (selected base noQuantum N parameter).resourcePool path ≤
      StoredOperands.compatibleSelectedEvents N :=
  (StoredOperands.compatibleSelected_accounted base noQuantum N parameter (fun _ => 1) path).1

/-- Every selected execution emits the original count of each nonclassical event. -/
lemma selected_quantumCount (parameter : CInputRef base (ParameterShape N))
    (event : Resource.Event (model N))
    (nonClassical : ∀ coordinate, event ≠ .classicalOperation coordinate)
    (path : (selected base noQuantum N parameter).Path) :
    ResourcePool.count event ((selected base noQuantum N parameter).resourcePool path) =
      ResourcePool.count event (StoredOperands.originalUnitaryEvents N) :=
  StoredOperands.compatibleSelected_quantumCount base noQuantum N parameter event nonClassical path

/-- The actual compute and release path contains exactly one original group invocation. -/
lemma selected_groupQueryCount (parameter : CInputRef base (ParameterShape N))
    (path : (selected base noQuantum N parameter).Path) :
    ResourcePool.count (model := model N) (.oracle .groupOperation)
      ((selected base noQuantum N parameter).resourcePool path) = 1 := by
  rw [selected_quantumCount base noQuantum N parameter (.oracle .groupOperation)
    (fun _ different => by cases different)]
  let wires := Native.nativeOracle_context_wires base noQuantum N
  let value := Native.zeroParameter N
  rw [← StoredOperands.originalMember_pool wires value,
    UnitaryCircuit.ofList_eventTrace_eq_eventCost
      (Native.declaredMember N wires value) BitWord.model .empty,
    UnitaryCircuit.unitaryCircuit_event_count_classical_context]
  exact Native.declaredMember_groupQueryCount N wires value

/-- The actual one-shot path contains bank preparation, the selected declared
stage, every source exponent measurement, and one paid bit packing. -/
lemma code_eventTrace (parameter : CInputRef base (ParameterShape N))
    (path : (code base noQuantum N parameter).Path) :
    (code base noQuantum N parameter).eventTrace path =
      (prepare base noQuantum N).eventTrace path.1 ++
        (selected base noQuantum N parameter).eventTrace path.2.2.1 ++
        (List.replicate (measurementBits N)
          (Circuit.zEvent (gates := AlgorithmGate.model)
            (oracles := ShortDLP.declaredModel N (Native.parameters N))
            (operations := BitWord.model) 2) ++
          [.classicalOperation (.nominalEncoding (.packFiniteBits (measurementBits N)))]) := by
  change (prepare base noQuantum N).eventTrace path.1 ++
    (((MeasurementCells.allocate (model := model N)
      (Native.bankContext base noQuantum N) 2 (measurementBits N)).eventTrace
      path.2.1.1 ++ []) ++
        ((selected base noQuantum N parameter).eventTrace path.2.2.1 ++
          ((Circuit.measurementSequence (allowAllocation := true) (gates := AlgorithmGate.model)
            (oracles := ShortDLP.declaredModel N (Native.parameters N))
            (operations := BitWord.model)
            (readouts base noQuantum N)).eventTrace path.2.2.2.1 ++
            [.classicalOperation (.nominalEncoding (.packFiniteBits (measurementBits N)))]))) = _
  rw [MeasurementCells.allocate_eventTrace, readouts_events]
  simp only [List.nil_append, List.append_nil, List.append_assoc]

/-- Forgetting order in that exact path yields the preparation charge, the
selected stage ledger, every Z outcome, and the one classical packing charge. -/
lemma code_resourcePool (parameter : CInputRef base (ParameterShape N))
    (path : (code base noQuantum N parameter).Path) :
    (code base noQuantum N parameter).resourcePool path =
      ResourcePool.ofList ((prepare base noQuantum N).eventTrace path.1) +
        ((selected base noQuantum N parameter).resourcePool path.2.2.1 +
          ((measurementBits N) • ResourcePool.singleton
            (Circuit.zEvent (gates := AlgorithmGate.model)
              (oracles := ShortDLP.declaredModel N (Native.parameters N))
              (operations := BitWord.model) 2) +
            ResourcePool.singleton
              (Resource.Event.classicalOperation
                (model := model N)
                (.nominalEncoding (.packFiniteBits (measurementBits N)))))) := by
  rw [Circuit.resourcePool, code_eventTrace]
  simp only [ResourcePool.ofList_append, ResourcePool.ofList_cons,
    ResourcePool.ofList_nil, add_zero,
    ResourcePool.ofList_replicate, ResourcePool.scale, add_assoc, Circuit.resourcePool]

private lemma prepare_groupQueryCount
    (path : (prepare base noQuantum N).Path) :
    ResourcePool.count (model := model N) (.oracle .groupOperation)
      (ResourcePool.ofList ((prepare base noQuantum N).eventTrace path)) = 0 := by
  simp only [prepare, Circuit.eventTrace, ZeroPreparation.eventTrace,
    ResourcePool.count_ofList]
  apply List.count_eq_zero_of_not_mem
  intro member
  obtain ⟨index, equality⟩ := List.mem_ofFn.mp member
  cases equality

/-- The entire one-shot program makes exactly one declared group query on
every runtime path; preparation, measurement and packing add none. -/
lemma code_groupQueryCount (parameter : CInputRef base (ParameterShape N))
    (path : (code base noQuantum N parameter).Path) :
    ResourcePool.count (model := model N) (.oracle .groupOperation)
      ((code base noQuantum N parameter).resourcePool path) = 1 := by
  rw [code_resourcePool, ResourcePool.count_add,
    ResourcePool.count_add, ResourcePool.count_add,
    prepare_groupQueryCount]
  rw [selected_groupQueryCount]
  simp [Circuit.zEvent, ResourcePool.count_nsmul, ResourcePool.count_singleton]

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared
