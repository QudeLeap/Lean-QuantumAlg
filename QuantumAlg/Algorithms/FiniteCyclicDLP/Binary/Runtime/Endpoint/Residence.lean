/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Samples
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Input
import all QuantumAlg.Core.Execution.Trace.Boundary
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Core.Base.Accounting.Context

/-! # The actual complete path never grows beyond the original physical bank -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace

noncomputable section

private def qubitCount : {kind : ProblemKind} → SpacePool kind → Nat
  | .classical, _ => 0
  | .quantum, pool => SpacePool.count (.quantumSystems 2) pool

private abbrev residentQubits {kind : ProblemKind} (ctx : RuntimeCtx kind) : Nat :=
  qubitCount ctx.residentSpace

private lemma residentQubits_addRetained {kind : ProblemKind} (ctx : RuntimeCtx kind)
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys) :
    residentQubits (ctx.addRetained key shape fresh) = residentQubits ctx := by
  cases kind
  · rfl
  · rw [residentQubits, RuntimeCtx.residentSpace_addRetained]
    simp [qubitCount]

private lemma residentQubits_addWorkspace {kind : ProblemKind} (ctx : RuntimeCtx kind)
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys) :
    residentQubits (ctx.addWorkspace key shape fresh) = residentQubits ctx := by
  cases kind
  · rfl
  · rw [residentQubits, RuntimeCtx.residentSpace_addWorkspace]
    simp [qubitCount]

private lemma visited_qubits_le_final {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    {allocation : Bool} (code : Circuit model pre post allocation) :
    ∀ (path : code.Path) (visit : RuntimeCtx model.kind),
      visit ∈ code.visitedContexts path → residentQubits visit ≤ residentQubits post := by
  induction code with
  | id | classical | classicalQuery | unitary | operandGate | wordQuery | measureZ
  | embed | quantumLayoutView | parallelClassical | parallelQuantum =>
      intro path visit present
      rw [List.mem_singleton.mp present]
  | retain ctx key shape fresh =>
      intro path visit present
      have equal := residentQubits_addRetained ctx key shape fresh
      rcases List.mem_cons.mp present with original | final
      · rw [original, equal]
      · rw [List.mem_singleton.mp final]
  | prepareZero ctx key layout fresh separate =>
      intro path visit present
      rcases List.mem_cons.mp present with original | final
      · rw [original]
        simp only [residentQubits, qubitCount, RuntimeCtx.residentSpace_addOwnedLayout]
        exact Nat.le_add_left _ _
      · rw [List.mem_singleton.mp final]
  | seq first second firstIH secondIH =>
      intro path visit present
      rcases List.mem_append.mp present with before | after
      · exact (firstIH path.1 visit before).trans
          (secondIH path.2 _ (second.input_mem_visitedContexts path.2))
      · exact secondIH path.2 visit after
  | ifBit _ hit miss firstIH secondIH | ifOutcome _ _ hit miss firstIH secondIH =>
      intro path visit present
      cases path with
      | inl hitPath => exact firstIH hitPath visit present
      | inr missPath => exact secondIH missPath visit present
  | iterate count body ih =>
      intro path visit present
      rcases List.mem_cons.mp present with original | later
      · rw [original]
      · obtain ⟨part, member, there⟩ := List.mem_flatten.mp later
        obtain ⟨index, rfl⟩ := List.mem_ofFn.mp member
        exact ih (path index) visit there
  | workspace ctx key shape fresh body ih =>
      intro path visit present
      have equal := residentQubits_addWorkspace ctx key shape fresh
      rcases List.mem_cons.mp present with original | later
      · rw [original]
      · rcases List.mem_append.mp later with inside | final
        · exact (ih path visit inside).trans_eq equal
        · rw [List.mem_singleton.mp final]

private lemma peak_qubits_le_of_visited
    (contexts : List (RuntimeCtx .quantum)) (limit : Nat)
    (bounded : ∀ visit ∈ contexts, residentQubits visit ≤ limit) :
    SpacePool.count (.quantumSystems 2) (Circuit.peak RuntimeCtx.residentSpace contexts) ≤
      limit := by
  induction contexts with
  | nil => exact Nat.zero_le limit
  | cons ctx tail ih =>
      change SpacePool.count (.quantumSystems 2)
        (SpacePool.max ctx.residentSpace (Circuit.peak RuntimeCtx.residentSpace tail)) ≤ limit
      rw [SpacePool.count_max]
      exact max_le (bounded ctx (.head _)) (ih (fun next member => bounded next (.tail _ member)))

universe u

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]

private lemma canonical_result_qubits :
    residentQubits (resultContext geometry G) = 2 * geometry.phaseWidth + geometry.orderWidth := by
  let ctx := resultContext geometry G
  have wires : ctx.quantumWires = geometry.layout.wires := by
    unfold ctx resultContext measured readoutContext samplesContext
    rw [RetainedCells.context_quantumWires, RuntimeCtx.quantumWires_addRetained,
      MeasurementCells.context_quantumWires]
    simpa only [RuntimeCtx.quantumLayout_wires] using (bankWires geometry G).symm
  change (resultContext geometry G).residentSpace (.quantumSystems 2) = _
  rw [RuntimeCtx.residentSpace_quantumSystems]
  have layoutWires := ctx.quantumLayout_wires.trans wires
  have dimensions := congrArg
    (fun values : List QuantumWire => (values.map QuantumWire.dimension).count (2 : ℕ+))
    layoutWires
  have same : ctx.quantumLayout.dimensionCount 2 = geometry.layout.dimensionCount 2 := by
    simpa only [QuantumLayout.wires, List.map_ofFn,
      Function.comp_def, QuantumLayout.dimensionCount, QuantumLayout.dimensions] using dimensions
  rw [same]
  unfold QuantumLayout.dimensionCount QuantumLayout.dimensions
  have qubits : (fun wire : Fin geometry.qubitCount => (geometry.layout.wire wire).dimension) =
      fun _ => (2 : ℕ+) := funext (geometryQubit geometry)
  rw [qubits, List.ofFn_const, List.count_replicate_self, Geometry.qubitCount]
  omega

/-- Every complete path of the actual single endpoint uses at most its original 2t+n qubits. -/
lemma run_qubits_le (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (path : (run geometry G fits).code.Path) :
    SpacePool.count (.quantumSystems 2) ((run geometry G fits).code.peakResidentSpace path) ≤
      2 * geometry.phaseWidth + geometry.orderWidth := by
  apply peak_qubits_le_of_visited
  intro visit present
  exact (visited_qubits_le_final (run geometry G fits).code path visit present).trans_eq
    (canonical_result_qubits geometry G)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
