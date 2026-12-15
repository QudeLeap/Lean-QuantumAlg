/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Accounting.Operations
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Native.Bounds

/-! # Physical query, inverse Fourier, readouts and resets add no native word instructions -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {ctx : RuntimeCtx .quantum}
    (prepare : Circuit (geometry.model G) ctx ctx)
    (same : geometry.layout.wires = ctx.quantumLayout.wires)
    (qubits : ∀ wire : Fin ctx.systemCount, (ctx.quantumLayout.wire wire).dimension = 2)
    (readouts : List (ZReadout ctx)) (scratch : CWriteRef ctx (.finite 2))

private lemma operationWeight_eq_of_inclusion {model : ExecutionModel}
    {small large : ResourcePool model} (bound : small ≤ large)
    (same : ∀ coord, ResourcePool.count (.classicalOperation coord) large =
      ResourcePool.count (.classicalOperation coord) small) :
    ResourcePool.weightedCount operationWeight large =
      ResourcePool.weightedCount operationWeight small := by
  obtain ⟨rest, rfl⟩ := exists_add_of_le bound
  have zero : ResourcePool.weightedCount operationWeight rest = 0 := by
    apply noOperationWork_of_count_zero
    intro coordinate
    simpa only [ResourcePool.count_add, Nat.add_eq_left] using same coordinate
  rw [ResourcePool.weightedCount_add, zero, Nat.add_zero]

/-- The paid preparation contributes the physical round's native word work. -/
lemma round_operationWork
    (path : (roundWithPreparation prepare same qubits readouts scratch).Path) :
    operationWork (roundWithPreparation prepare same qubits readouts scratch) path =
      operationWork prepare path.1.1 := by
  apply operationWeight_eq_of_inclusion
  · apply ResourcePool.le_iff_count.mpr
    intro event
    rw [round_event_sum]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  · intro coordinate
    exact round_classical_operation_count prepare same qubits readouts scratch coordinate path

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
