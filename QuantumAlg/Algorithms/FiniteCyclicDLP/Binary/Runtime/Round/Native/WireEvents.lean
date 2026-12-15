/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Native.Bounds

/-! # Preparation and measurement coordinates on the existing sampling bank -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {ctx : RuntimeCtx .quantum}
    (prepare : Circuit (geometry.model G) ctx ctx)
    (same : geometry.layout.wires = ctx.quantumLayout.wires)
    (qubits : ∀ wire : Fin ctx.systemCount, (ctx.quantumLayout.wire wire).dimension = 2)
    (readouts : List (ZReadout ctx)) (scratch : CWriteRef ctx (.finite 2))

/-- A complete sample reuses the existing bank, with no native preparation event. -/
lemma round_preparation_count_zero (dimension : ℕ+)
    (path : (roundWithPreparation prepare same qubits readouts scratch).Path)
    (prepared : ResourcePool.count (.preparation (model := geometry.model G) dimension)
      (prepare.resourcePool path.1.1) = 0) :
    ResourcePool.count (.preparation (model := geometry.model G) dimension)
      ((roundWithPreparation prepare same qubits readouts scratch).resourcePool path) = 0 := by
  rw [round_count_before_readout prepare same qubits readouts scratch
    (.preparation dimension) (by simp) (by simp) path,
    UnitaryCircuit.unitaryCircuit_event_count_classical_context]
  simp [prepared]

/-- The samples and reset each pay for the measured qubits in the original bank. -/
lemma round_measurement_count_le (dimension : ℕ+)
    (path : (roundWithPreparation prepare same qubits readouts scratch).Path)
    (prepared : ResourcePool.count (.measurement (model := geometry.model G) dimension)
      (prepare.resourcePool path.1.1) = 0) :
    ResourcePool.count (.measurement (model := geometry.model G) dimension)
      ((roundWithPreparation prepare same qubits readouts scratch).resourcePool path) ≤
      (readouts.length + ctx.systemCount) * (if (2 : ℕ+) = dimension then 1 else 0) := by
  let clear := clearCode (G := G) (geometry := geometry) qubits scratch
  let event : Resource.Event (geometry.model G) := .measurement dimension
  have sameDimension :
      (Resource.Event.measurement (model := geometry.model G) (2 : ℕ+) = .measurement dimension) ↔
        (2 : ℕ+) = dimension := by
    constructor
    · intro same
      injection same
    · intro same
      rw [same]
  have resetBudget : (clear.resourcePool path.2.2.2) ≤
      ctx.systemCount • ZReset.eventEnvelope 2
        (ResourcePool.singleton (model := geometry.model G) (.gate .singleQubit)) :=
    roundReset_pool_le (G := G) geometry qubits scratch path.2.2.2
  have reset := ResourcePool.le_iff_count.mp resetBudget event
  rw [ResourcePool.count_nsmul, ZReset.eventEnvelope, ResourcePool.count_add,
    ResourcePool.count_singleton, ResourcePool.count_singleton] at reset
  let code := roundWithPreparation prepare same qubits readouts scratch
  change ResourcePool.count event (code.resourcePool path) ≤ _
  rw [round_event_sum, query_round_pool (G := G) same path.1.2,
    fourier_round_pool (G := G) same path.2.1,
    UnitaryCircuit.unitaryCircuit_event_count_classical_context,
    round_measure_pool (G := G) qubits readouts path.2.2.1]
  by_cases qubit : (2 : ℕ+) = dimension
  · have exactReset : ResourcePool.count event (clear.resourcePool path.2.2.2) ≤
        ctx.systemCount := by
      simpa [event, sameDimension, qubit] using reset
    simpa [event, sameDimension, qubit, prepared] using
      Nat.add_le_add_left exactReset readouts.length
  · have noReset : ResourcePool.count event (clear.resourcePool path.2.2.2) ≤ 0 := by
      simpa [event, sameDimension, qubit] using reset
    simpa [event, sameDimension, qubit, prepared] using noReset

/-- The actual round emits no Toffoli gates if the bank preparation emits none. -/
lemma round_toffoli_count_zero
    (path : (roundWithPreparation prepare same qubits readouts scratch).Path)
    (prepared : ResourcePool.count (.gate (model := geometry.model G) .toffoli)
      (prepare.resourcePool path.1.1) = 0) :
    ResourcePool.count (.gate (model := geometry.model G) .toffoli)
      ((roundWithPreparation prepare same qubits readouts scratch).resourcePool path) = 0 := by
  rw [round_count_before_readout prepare same qubits readouts scratch
    (.gate .toffoli) (by simp) (by simp) path,
    UnitaryCircuit.unitaryCircuit_event_count_classical_context]
  rw [prepared]
  simp only [reduceCtorEq, ite_false, Nat.zero_add]
  exact (inverseFourierWord_event_count geometry (.gate .toffoli)).trans (by simp)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
