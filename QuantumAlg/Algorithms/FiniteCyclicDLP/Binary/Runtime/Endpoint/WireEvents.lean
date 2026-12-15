/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.NativePaths.Prefix
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.PreparationEvents
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.OperationSupport
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.Query
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Native.WireEvents
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.WireEvents

/-! # The same native DLP run pays once to prepare its bank and pays for each read and reset -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace

noncomputable section

universe u

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]

local notation "m" => Geometry.model geometry G

private lemma scope_preparation_uses_existing_wires
    (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth) {inner : RuntimeCtx .quantum}
    (cells : Cells inner (controlShapes geometry ++ retryShapes geometry))
    (distinct : cells.Distinct) (lift : Transport (resultContext geometry G) inner)
    (same : (resultContext geometry G).quantumWires = inner.quantumWires)
    (extension : WorkspacePrefix (resultContext geometry G) inner) :
    let stage := scopedRoundsAt geometry G fits cells distinct lift same extension
    ∀ path : stage.preparation.Path,
      (∀ dimension, ResourcePool.count (.preparation (model := m) dimension)
        (stage.preparation.resourcePool path) = 0) ∧
      (∀ dimension, ResourcePool.count (.measurement (model := m) dimension)
        (stage.preparation.resourcePool path) = 0) := by
  intro stage path
  let kept := RetainedCells.entryPrefix (measured geometry G) (resultShapes geometry) ++
    readoutPrefix geometry G (capacity geometry)
  let prior := ownedWorkspacePrefix extension ++ kept
  let after := (inputContext geometry G).entries
  have identity : inner.entries = prior ++ .ownedLayout ⟨3⟩ geometry.layout :: after :=
    extension.preservesEntry _ _ _ (result_entries geometry G)
  exact (prepareOwned_fixedWireEvents geometry G prior after ⟨3⟩ identity stage.inputs.order fits
    path).2

private lemma run_event_count_opening_add_scope
    (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (event : Resource.Event m) (path : (run geometry G fits).code.Path) :
    ResourcePool.count event ((run geometry G fits).code.resourcePool path) =
      ResourcePool.count event ((prepareBank geometry G).resourcePool path.1) +
        ResourcePool.count event ((scopedBody geometry G fits).resourcePool path.2.2.2) := by
  let bank := prepareBank geometry G
  let readout := allocateReadouts geometry G (capacity geometry)
  let result := allocateResult geometry G
  let scope := scopedBody geometry G fits
  change ResourcePool.count event ((bank.seq (readout.seq (result.seq scope))).resourcePool
    path) = _
  rw [Circuit.resourcePool_count_seq bank (readout.seq (result.seq scope)) event path,
    Circuit.resourcePool_count_seq readout (result.seq scope) event path.2,
    Circuit.resourcePool_count_seq result scope event path.2.2]
  have silentReadouts := (readout_allocation_quiet (G := G) geometry (capacity geometry) path.2.1).1
  have silentResult := RetainedCells.allocate_eventTrace (model := m) (measured geometry G)
    (resultShapes geometry) path.2.2.1
  have zeroReadouts : ResourcePool.count event (readout.resourcePool path.2.1) = 0 := by
    unfold Circuit.resourcePool
    rw [silentReadouts, ResourcePool.ofList_nil, ResourcePool.count_zero]
  have zeroResult : ResourcePool.count event (result.resourcePool path.2.2.1) = 0 := by
    unfold Circuit.resourcePool
    rw [show result.eventTrace path.2.2.1 = [] from silentResult,
      ResourcePool.ofList_nil, ResourcePool.count_zero]
  rw [zeroReadouts, zeroResult, Nat.zero_add, Nat.zero_add]

/-- The actual runtime opens the exact original-size bank once and never prepares extra qubits. -/
lemma run_preparation_event_count (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (dimension : ℕ+) (path : (run geometry G fits).code.Path) :
    ResourcePool.count (.preparation (model := m) dimension)
      ((run geometry G fits).code.resourcePool path) =
      ResourcePool.count (.preparation (model := m) dimension)
        (ResourcePool.singleton (model := m) (.preparation (2 : ℕ+)) geometry.qubitCount) := by
  let event : Resource.Event m := .preparation dimension
  have rounds := scopedBody_physical_event_le geometry G fits event 0
    (fun _ => by simp [event]) (fun _ => by simp [event])
    (fun cells distinct lift same extension slot chosen => by
      let stage := scopedRoundsAt geometry G fits cells distinct lift same extension
      have noNew := scope_preparation_uses_existing_wires geometry G fits cells distinct lift same
        extension chosen.1.1
      exact (round_preparation_count_zero stage.preparation stage.same stage.qubits
        (List.ofFn (stage.readouts slot)) stage.reset dimension chosen (noNew.1 dimension)).le)
    path.2.2.2
  have zero := Nat.eq_zero_of_le_zero (by simpa only [Nat.mul_zero] using rounds)
  rw [run_event_count_opening_add_scope, prepareBank_pool_exact, zero, Nat.add_zero]

/-- The trace records one event per sampled wire and one per wire reset in each selected round. -/
lemma run_measurement_event_count_le (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (dimension : ℕ+) (path : (run geometry G fits).code.Path) :
    ResourcePool.count (.measurement (model := m) dimension)
      ((run geometry G fits).code.resourcePool path) ≤
        capacity geometry * (4 * geometry.phaseWidth + geometry.orderWidth) *
          (if (2 : ℕ+) = dimension then 1 else 0) := by
  let event : Resource.Event m := .measurement dimension
  let perRound := (4 * geometry.phaseWidth + geometry.orderWidth) *
    (if (2 : ℕ+) = dimension then 1 else 0)
  have quiet := prepareBank_original_count_zero geometry event
    (fun _ => by simp [event]) path.1
  have rounds := scopedBody_physical_event_le geometry G fits event perRound
    (fun _ => by simp [event]) (fun _ => by simp [event])
    (fun cells distinct lift same extension slot chosen => by
      let stage := scopedRoundsAt geometry G fits cells distinct lift same extension
      have noNew := scope_preparation_uses_existing_wires geometry G fits cells distinct lift same
        extension chosen.1.1
      have measured := round_measurement_count_le stage.preparation stage.same stage.qubits
        (List.ofFn (stage.readouts slot)) stage.reset dimension chosen (noNew.2 dimension)
      rw [List.length_ofFn, resident_qubitCount geometry stage.same] at measured
      have total : geometry.phaseWidth + geometry.phaseWidth +
          (2 * geometry.phaseWidth + geometry.orderWidth) =
            4 * geometry.phaseWidth + geometry.orderWidth := by omega
      exact measured.trans_eq (congrArg (fun count => count * _) total)) path.2.2.2
  change ResourcePool.count event ((run geometry G fits).code.resourcePool path) ≤ _
  rw [run_event_count_opening_add_scope, quiet, Nat.zero_add]
  simpa only [perRound, Nat.mul_assoc] using rounds

/-- The same actual run preserves the original zero-Toffoli ledger. -/
lemma run_toffoli_event_count_zero (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (path : (run geometry G fits).code.Path) :
    ResourcePool.count (.gate (model := m) .toffoli) ((run geometry G fits).code.resourcePool
      path) = 0 := by
  let event : Resource.Event m := .gate .toffoli
  have quiet := prepareBank_original_count_zero geometry event
    (fun _ => by simp [event]) path.1
  have rounds := scopedBody_physical_event_le geometry G fits event 0
    (fun _ => by simp [event]) (fun _ => by simp [event])
    (fun cells distinct lift same extension slot chosen => by
      let stage := scopedRoundsAt geometry G fits cells distinct lift same extension
      let kept := RetainedCells.entryPrefix (measured geometry G) (resultShapes geometry) ++
        readoutPrefix geometry G (capacity geometry)
      let prior := ownedWorkspacePrefix extension ++ kept
      let after := (inputContext geometry G).entries
      have identity := extension.preservesEntry kept after _ (result_entries geometry G)
      have noToffoli := prepareOwned_toffoli_zero geometry G prior after ⟨3⟩ identity
        stage.inputs.order fits chosen.1.1
      exact (round_toffoli_count_zero stage.preparation stage.same stage.qubits
        (List.ofFn (stage.readouts slot)) stage.reset chosen noToffoli).le) path.2.2.2
  have zero := Nat.eq_zero_of_le_zero (by simpa only [Nat.mul_zero] using rounds)
  change ResourcePool.count event ((run geometry G fits).code.resourcePool path) = 0
  rw [run_event_count_opening_add_scope, quiet, zero, Nat.zero_add]

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
