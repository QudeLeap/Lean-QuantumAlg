/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.ClassicalEvents
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.Sample.GateCounts

/-! # The same actual EH execution retains its original native gate allowances -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution ClassicalRoutines

noncomputable section

private abbrev gateEvent (N : Nat) (coordinate : AlgorithmGate.Coordinate) :
    Resource.Event (model N) := .gate coordinate

private lemma setup_gate_zero (N : Nat) (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (gateEvent N coordinate) (setupEventBudget N) = 0 := by
  simp [setupEventBudget, setupPrefixEvents, Modular.NativePower.Runtime.eventEnvelope,
    Modular.NativePower.exponentEnvelope, Modular.NativePower.bitEnvelope,
    Modular.NativePower.multiplyEnvelope]

private lemma selector_gate_zero (N : Nat) (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (gateEvent N coordinate) (Retry.selectionEventBudget N) = 0 := by
  simp [Retry.selectionEventBudget, FirstAccepted.Direct.Optional.eventEnvelope,
    FirstAccepted.Direct.copyTrace]

private lemma firstCompleted_gate (N : Nat) (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (gateEvent N coordinate) (firstCompletedPool N) =
      16 * ResourcePool.count (gateEvent N coordinate) (memberEventBudget N) +
        16 * ResourcePool.count (gateEvent N coordinate) (resetEventBudget N) := by
  let gate := gateEvent N coordinate
  have selected : ResourcePool.count gate (Retry.selectionEventBudget N) = 0 :=
    selector_gate_zero N coordinate
  have setup : ResourcePool.count gate (setupEventBudget N) = 0 :=
    setup_gate_zero N coordinate
  have draw := draw_outside_zero N gate (fun _ => by simp [gate])
  have recover := recovery_outside_zero gate (fun _ => by simp [gate]) N (arithmeticBits N + 1)
  change ResourcePool.count gate (firstCompletedPool N) = _
  simp only [firstCompletedPool, initialBatchEventBudget, roundTailPool,
    initialSamplingEventBudget, copiedObservationPool, copiedReusePool, ResourcePool.count_add,
    ResourcePool.count_scale, draw, recoveryEventBudget, recover, selected, setup]
  simp [preparationEventBudget, Batch.copyEvent, Retry.packEvent, gate, eq_comm]
  omega

private lemma nextCompleted_gate (N : Nat) (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (gateEvent N coordinate) (nextCompletedPool N) =
      16 * ResourcePool.count (gateEvent N coordinate) (memberEventBudget N) +
        17 * ResourcePool.count (gateEvent N coordinate) (resetEventBudget N) := by
  let gate := gateEvent N coordinate
  have selected : ResourcePool.count gate (Retry.selectionEventBudget N) = 0 :=
    selector_gate_zero N coordinate
  have setup : ResourcePool.count gate (setupEventBudget N) = 0 :=
    setup_gate_zero N coordinate
  have draw := draw_outside_zero N gate (fun _ => by simp [gate])
  have recover := recovery_outside_zero gate (fun _ => by simp [gate]) N (arithmeticBits N + 1)
  change ResourcePool.count gate (nextCompletedPool N) = _
  simp only [nextCompletedPool, reusedBatchEventBudget, roundTailPool, laterSamplingEventBudget,
    copiedReusePool, ResourcePool.count_add, ResourcePool.count_scale, draw, recoveryEventBudget,
    recover, selected, setup]
  simp [Batch.copyEvent, Retry.packEvent, gate]
  omega

private lemma completed_gate_formula (count member reset : Nat) :
    (16 * member + 16 * reset) + count * (16 * member + 17 * reset) =
      16 * (count + 1) * member + (17 * (count + 1) - 1) * reset := by
  have resets : 17 * (count + 1) - 1 = 17 * count + 16 := by omega
  rw [resets]
  ring

private lemma completedEventBudget_gate (N count : Nat) (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (gateEvent N coordinate) (completedEventBudget N count) =
      16 * count * ResourcePool.count (gateEvent N coordinate) (memberEventBudget N) +
        (17 * count - 1) * ResourcePool.count (gateEvent N coordinate) (resetEventBudget N) := by
  cases count with
  | zero => simp [completedEventBudget]
  | succ count =>
      let gate := gateEvent N coordinate
      let member := ResourcePool.count gate (memberEventBudget N)
      let reset := ResourcePool.count gate (resetEventBudget N)
      change ResourcePool.count gate (firstCompletedPool N + ResourcePool.scale count
        (nextCompletedPool N)) = 16 * (count + 1) * member + (17 * (count + 1) - 1) * reset
      have first : ResourcePool.count gate (firstCompletedPool N) = 16 * member + 16 * reset :=
        firstCompleted_gate N coordinate
      have later : ResourcePool.count gate (nextCompletedPool N) = 16 * member + 17 * reset :=
        nextCompleted_gate N coordinate
      rw [ResourcePool.count_add, ResourcePool.count_scale, first, later]
      exact completed_gate_formula count member reset

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
    (N : Nat) (input : Input N) (count : Nat)

include input in
/-- Every timed and recovered path retains the original member and reset gate cap. -/
lemma borrowedRun_gate_count_le (coordinate : AlgorithmGate.Coordinate)
    (path : (borrowedRun base noQuantum N count).code.Path) :
    ResourcePool.count (gateEvent N coordinate)
      ((borrowedRun base noQuantum N count).code.resourcePool path) ≤
      16 * count * ResourcePool.count (gateEvent N coordinate) (memberEventBudget N) +
        (17 * count - 1) * ResourcePool.count (gateEvent N coordinate) (resetEventBudget N) :=
  ((ResourcePool.le_iff_count.mp (borrowedRun_pool_le base noQuantum N input count path))
    (gateEvent N coordinate)).trans_eq (completedEventBudget_gate N count coordinate)

include input in
/-- The granted group oracle remains a query and no actual peripheral Toffoli is emitted. -/
lemma borrowedRun_toffoli_count (path : (borrowedRun base noQuantum N count).code.Path) :
    ResourcePool.count (gateEvent N .toffoli)
      ((borrowedRun base noQuantum N count).code.resourcePool path) = 0 := by
  have bound := borrowedRun_gate_count_le base noQuantum N input count .toffoli path
  rw [member_toffoli_zero, reset_gate_count] at bound
  simpa using bound

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
