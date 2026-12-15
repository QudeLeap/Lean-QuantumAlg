/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Native.Bounds
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.PathResources

/-! # The actual original-query round preserves the source's per-order gate budgets -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {ctx : RuntimeCtx .quantum}
    (prepare : Circuit (geometry.model G) ctx ctx)
    (same : geometry.layout.wires = ctx.quantumLayout.wires)
    (qubits : ∀ wire : Fin ctx.systemCount, (ctx.quantumLayout.wire wire).dimension = 2)
    (readouts : List (ZReadout ctx)) (scratch : CWriteRef ctx (.finite 2))

private abbrev countedReset : Circuit (geometry.model G) ctx ctx :=
  clearCode (G := G) (geometry := geometry) qubits scratch

private abbrev countedRound : Circuit (geometry.model G) ctx ctx :=
  roundWithPreparation (G := G) (geometry := geometry) prepare same qubits readouts scratch

/-- The actual round adds the exact original Fourier CNOTs to its actual paid preparation. -/
lemma round_cnot_exact
    (path : (countedRound prepare same qubits readouts scratch).Path) :
    ResourcePool.count (model := geometry.model G) (.gate .cnot)
      ((countedRound prepare same qubits readouts scratch).resourcePool path) =
      ResourcePool.count (model := geometry.model G) (.gate .cnot) (prepare.resourcePool path.1.1) +
      2 * (2 * geometry.phaseWidth.choose 2 + 3 * (geometry.phaseWidth / 2)) := by
  rw [round_count_before_readout prepare same qubits readouts scratch
    (.gate .cnot) (by simp) (by simp) path,
    UnitaryCircuit.unitaryCircuit_event_count_classical_context]
  simp only [reduceCtorEq, ite_false, Nat.add_zero]
  apply congrArg (Nat.add _)
  exact (inverseFourierWord_event_count geometry (.gate .cnot)).trans (by simp)

/-- The single-qubit ledger charges both preparations and every possible real terminal X. -/
lemma round_single_original_le
    (residency : ctx.systemCount = 2 * geometry.phaseWidth + geometry.orderWidth)
    (path : (countedRound prepare same qubits readouts scratch).Path) :
    ResourcePool.count (model := geometry.model G) (.gate .singleQubit)
      ((countedRound prepare same qubits readouts scratch).resourcePool path) ≤
      ResourcePool.count (model := geometry.model G) (.gate .singleQubit)
        (prepare.resourcePool path.1.1) +
      2 * (geometry.phaseWidth + 3 * geometry.phaseWidth.choose 2) +
      (2 * geometry.phaseWidth + geometry.orderWidth) := by
  let event : Resource.Event (geometry.model G) := .gate .singleQubit
  have clearCount := round_reset_native_le (G := G) qubits scratch event (by simp [event])
    path.2.2.2
  let reset := countedReset (G := G) (geometry := geometry) qubits scratch
  have clearBound : ResourcePool.count event (reset.resourcePool path.2.2.2) ≤
      2 * geometry.phaseWidth + geometry.orderWidth := by
    simpa [event, residency] using clearCount
  simp only [event] at clearBound
  rw [round_event_sum, query_round_pool (G := G) same path.1.2,
    round_fourier_single (G := G) same path.2.1,
    round_measure_pool (G := G) qubits readouts path.2.2.1]
  simp only [ResourcePool.count_nsmul, ResourcePool.count_singleton, reduceCtorEq, ite_false,
    Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add_left clearBound _) _

/-- The physical sampling round never charges the original ambient classical group service. -/
lemma round_classicalQuery_zero (coordinate : (geometry.model G).classicalOracles.Coordinate)
    (path : (countedRound prepare same qubits readouts scratch).Path)
    (absent : ResourcePool.count (.classicalQuery (model := geometry.model G) coordinate)
      (prepare.resourcePool path.1.1) = 0) :
    ResourcePool.count (.classicalQuery (model := geometry.model G) coordinate)
      ((countedRound prepare same qubits readouts scratch).resourcePool path) = 0 := by
  rw [round_count_before_readout prepare same qubits readouts scratch
    (.classicalQuery coordinate) (by simp) (by simp) path,
    UnitaryCircuit.unitaryCircuit_event_count_classical_context]
  simp [absent]

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
