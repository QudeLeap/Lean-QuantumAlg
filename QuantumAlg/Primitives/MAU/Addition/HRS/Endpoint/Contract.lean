/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm
public import QuantumAlg.Core.Execution.Owned.Borrowed.Qubits
public import QuantumAlg.Components.GateModel.Algorithm
public import QuantumAlg.Primitives.MAU.Addition.HRS.Semantics
import all QuantumAlg.Core.Algorithm.AlgorithmRun
import all QuantumAlg.Core.Algorithm.ExecutionState.Map
import all QuantumAlg.Core.Algorithm.Problem
import all QuantumAlg.Core.Algorithm.Solves
import all QuantumAlg.Core.Algorithm.Unitary.Requirement
import all QuantumAlg.Core.Execution.Owned.Borrowed.Unitary
import all QuantumAlg.Core.Execution.Owned.Borrowed.Qubits
import all QuantumAlg.Core.Execution.Owned.Borrowed.Coordinates
import all QuantumAlg.Core.Execution.Owned.Borrowed.CoordinateAgreement
import all QuantumAlg.Core.Execution.Borrowed.Unitary
import all QuantumAlg.Core.Execution.Output
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Base.Gate.Unitary.Reindex
import all QuantumAlg.Primitives.MAU.Addition.HRS.Semantics
import all QuantumAlg.Primitives.MAU.Addition.HRS.NativeResources
public import QuantumAlg.Primitives.MAU.Addition.HRS.Endpoint.Execution
import all QuantumAlg.Primitives.MAU.Addition.HRS.Endpoint.Execution
import all QuantumAlg.Primitives.MAU.Addition.HRS.Endpoint.Size
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import QuantumAlg.Util.Entrypoint.Bootstrap

/-!
# Complete one-dirty constant addition

The actual recursive HRS program uses one supplied owned word and one supplied
borrowed bit. Its complete output retains both. The borrowed bit and every
external-reference correlation are restored by the full operator identity,
independently of input purity [HRS16, paper.tex:175-177,232-260].
-/

namespace QuantumAlg.MAU.Addition.HRS

noncomputable section

variable {interpretation : OracleModel.empty.Interpretation}

local instance {α : Type} : DecidableEq α := Classical.decEq α

open Execution.OwnedBorrowedQubits

/-- Independent complete constant-addition contract with one borrowed bit.

**Input.**

- One supplied owned width-qubit word and one supplied borrowed qubit,
in any joint normalized state, including mixed inputs and correlations with an
arbitrary external reference. The fitted classical constant is a compilation
parameter and occupies no runtime register. No initialization is assumed.
**Output.**

- Both words remain live. The owned word undergoes addition of the
constant modulo 2^width, and the borrowed bit undergoes identity. This is an
exact full-state operator specification, including its phase and reference.
**Resource budget.**

- Each of the literal X, CNOT and Toffoli coordinates has
cap width*(39*clog(2,width)+1). Unit-duration depth has that same bound.
The stored code contains at most
`2 * (width * (39 * Nat.clog 2 width + 1)) + (1 + 16 * (width - 1)) + 2` nodes.
Resident
space is width+1 dimension-two systems; owned auxiliary space is width systems.
There are no classical bits or systems of other dimensions. The borrowed bit
is one of those resident systems and is not counted as another owned word.
**Success.**

- The unit result has probability one. The joint-state target and
complete borrowed classical-quantum-reference restoration hold for every input.
Width zero is the zero-event identity retaining the one supplied borrowed bit.
**Source.**

- Arbitrarily correlated dirty borrowing and recursive constant
addition in [HRS16, paper.tex:175-177,232-260]. The explicit native and depth
formulas are bounds proved for this actual recursive construction.
-/
public def problem (width : Nat) (constant : Fin (2 ^ width)) :
    Problem (.quantum AlgorithmGate.model .empty)
      (context width 1) (context width 1) .unit where
  Witness := Unit
  valid := fun _ _ _ => True
  initialization := fun _ _ _ => True
  accepts := fun _ _ _ _ => True
  successLB := fun _ _ => ⟨1, le_rfl⟩
  states := fun _ _ => [StateRequirement.unitary (nativeOperator width constant)]
  resources :=
    { events := (width * (39 * Nat.clog 2 width + 1)) •
        ResourcePool.ofList (model := .quantum AlgorithmGate.model .empty)
          [.gate .singleQubit, .gate .cnot, .gate .toffoli]
      resident := SpacePool.ofCounts [(.quantumSystems 2, width + 1)]
      auxiliary := SpacePool.ofCounts [(.quantumSystems 2, width)]
      codeSize := 2 * (width * (39 * Nat.clog 2 width + 1)) + (1 + 16 * (width - 1)) + 2 }
  quantumTimeLimit := width * (39 * Nat.clog 2 width + 1)

private lemma actual_events (width : Nat) (constant : Fin (2 ^ width))
    (path : (code width constant).Path) :
    (code width constant).resourcePool path ≤ nativeBudget width := by
  change ResourcePool.ofList (nativeProgram width constant).eventTrace ≤ _
  have cost : (nativeProgram width constant).eventCost =
      (oneDirtyProgram width constant).eventCost :=
    Execution.unitaryOfEqualWires_cost
      (QubitLayout.canonical (oneDirtyEncoding width).width).toQuantum
      (context width 1).quantumLayout (supplied_wires width)
      (oneDirtyProgram width constant) .empty .empty
  rw [UnitaryCircuit.ofList_eventTrace_eq_eventCost, cost]
  exact hrsOneDirty_native_bound width constant

private lemma actual_restoration
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty).Environment)
    (width : Nat) (constant : Fin (2 ^ width))
    {Reference : Register} {H : Type} [Fintype H]
    (state : Execution.State (context width 1) Reference
      (ClassicalOracleModel.empty.HiddenState × H)) :
    (code width constant).BorrowedRestored Reference state
      ((code width constant).execute environment Reference state) := by
  apply Circuit.borrowedRestored_unitary_complement
    (nativeProgram width constant) environment
    (complementaryOperator width 1 (wordTranslation width constant.val))
  rw [nativeProgram_matrix]
  exact wordOperator_complement width 1 (wordTranslation width constant.val)

private lemma actual_run_restoration
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty).Environment)
    (width : Nat) (constant : Fin (2 ^ width))
    {Reference : Register}
    (input : Execution.OracleInput .empty (context width 1) Reference) :
    (algorithm width constant).run.RestoresBorrowed environment input := by
  change Execution.observeBorrowedAfter (code width constant) Reference
      ((code width constant).execute environment Reference
        (input.state.mapClassical (fun value => (value.1, (value.2, value.1))))) =
    Execution.observeBorrowed Reference input.state
  refine (actual_restoration environment width constant
    (input.state.mapClassical (fun value => (value.1, (value.2, value.1))))).trans ?_
  refine Eq.trans ?_ (Execution.observeBorrowed_mapClassical input.state
    (fun value => (value.1, (value.2, value.1))) (fun _ => rfl))
  apply congrArg (Execution.observeBorrowed Reference)
  exact ExecutionState.executionState_mapClassical_congr_decision _ _ _
    (fun _ => rfl) _ _

/-- The actual one-dirty adder meets its independent state, restoration and resource contract. -/
private lemma literal_space (width : Nat) :
    space width = SpacePool.ofCounts [(.quantumSystems 2, width)] := by
  ext axis
  cases axis <;> simp [space, SpacePool.spacePool_apply_ofCounts]

@[entrypoint] public theorem main (width : Nat) (constant : Fin (2 ^ width)) :
    ∃ candidate, Algorithm.Solves (allowAllocation := true) candidate (problem width constant) := by
  refine ⟨algorithm width constant, ?_⟩
  constructor
  · intro _environment _witness Reference input _valid _initialized
    apply le_of_eq
    symm
    apply (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr
    intro _pair _supported
    trivial
  · intro environment _witness Reference input _valid _initialized requirement present
    have same : requirement = StateRequirement.unitary (nativeOperator width constant) :=
      List.mem_singleton.mp present
    subst requirement
    exact StateRequirement.unitary_holds environment (nativeOperator width constant)
      (nativeProgram width constant)
      (nativeProgram_matrix (interpretation := environment.quantum) width constant)
      (Output.all (context width 1) .unit) input
  · intro environment _witness Reference input _valid _initialized
    exact actual_run_restoration environment width constant input
  · intro _environment _witness _Reference _input _valid _initialized path _supported
    exact actual_events width constant path
  · intro _environment _witness _Reference _input _valid _initialized path _supported axis
    change Nat.max ((context width 1).residentSpace axis) 0 ≤
      SpacePool.ofCounts [(.quantumSystems 2, width + 1)] axis
    rw [context_resident, ← literal_space]
    exact le_of_eq (Nat.max_zero _)
  · intro _environment _witness _Reference _input _valid _initialized path _supported axis
    change Nat.max ((context width 1).auxiliarySpace axis) 0 ≤
      SpacePool.ofCounts [(.quantumSystems 2, width)] axis
    rw [context_auxiliary, ← literal_space]
    exact le_of_eq (Nat.max_zero _)
  · intro _environment _witness _Reference _input _valid _initialized path _supported
    apply (Circuit.quantumTime_le_unitDepth _ _).trans
    change DepthExpr.depthEval (fun _ => 1)
      ((nativeProgram width constant).eventDepth .empty .empty) ≤ _
    rw [nativeProgram, Execution.unitaryOfEqualWires_depth,
      UnitaryCircuit.unitaryCircuit_unit_depth_classical_context]
    exact hrsOneDirty_depth_bound width constant
  · change 1 + (nativeProgram width constant).size ≤ _
    rw [nativeProgram, Execution.unitaryOfEqualWires_size, hrsOneDirty_size]
    have count := hrsOneDirty_event_count_bound width constant
    change _ ≤ 2 * (width * (39 * Nat.clog 2 width + 1)) + (1 + 16 * (width - 1)) + 2
    omega

end

end QuantumAlg.MAU.Addition.HRS
