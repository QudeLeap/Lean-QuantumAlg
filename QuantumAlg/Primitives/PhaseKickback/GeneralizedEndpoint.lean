/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.PhaseKickback.GeneralizedEndpoint.Execution
import all QuantumAlg.Primitives.PhaseKickback.GeneralizedEndpoint.Execution

public import QuantumAlg.Primitives.PhaseKickback.Construction
public import QuantumAlg.Core.Algorithm
public import QuantumAlg.Core.Algorithm.Unitary.Requirement
public import QuantumAlg.Core.Execution.Owned.Qubits
import all QuantumAlg.Primitives.PhaseKickback.Construction
import all QuantumAlg.Primitives.PhaseKickback.Basic
import all QuantumAlg.Core.Algorithm.AlgorithmRun
import all QuantumAlg.Core.Algorithm.Problem
import all QuantumAlg.Core.Algorithm.Solves
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Core.Algorithm.Unitary.Requirement
import all QuantumAlg.Core.Execution.Owned.Qubits
import all QuantumAlg.Core.Execution.Borrowed.Empty
import all QuantumAlg.Core.Execution.Output
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Core.Base.UnitaryCircuit.Physical
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Base.Gate.Unitary.Reindex
import all QuantumAlg.Core.Algorithm.Unitary.Borrowed

/-!
# Complete eigenvalue phase kickback

The actual query has an independent full-operator target and a complete
supplied register. The original exact phase identity is retained alongside
the common execution contract.
-/

namespace QuantumAlg.GeneralizedPhaseKickback

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

open Execution.OwnedQubits NormalizedVector

variable {n : Nat}

/-- Complete controlled-unitary phase-kickback contract.

**Input.** A supplied owned 1 + n-qubit register in any normalized joint
state, with arbitrary external reference extensions. The controlled source-unitary query is supplied
by the source access model.
**Output.** Every original system remains live. The joint final state is the
exact controlled-unitary action tensor the identity on every reference. The
classical result is unit. The exact source phase identity additionally covers
every source eigenstate and arbitrary control amplitudes.
**Resource budget.** The complete syntax has three nodes.
One controlled unitary query and unit-query depth at most one.
Resident and owned auxiliary space each count the same 1 + n supplied qubits.
No new quantum or classical storage is allocated.
**Success.** Probability one and exact full-operator action.
**Source.** The source query and its phase-kickback action are [CEMM98, cemm6.tex:140-166].
-/
@[expose] public def problem (n : Nat) :
    Problem (model n) (context (1 + n)) (context (1 + n)) .unit where
  Witness := UnitaryOperator (Qubits n)
  valid := fun environment U _ => environment.quantum = UnitarySource.interpretation U true
  initialization := fun _ _ _ => True
  accepts := fun _ _ _ _ => True
  successLB := fun _ _ => ⟨1, le_rfl⟩
  states := fun _ U => [StateRequirement.unitary (semanticOperator U)]
  resources :=
    { events := ResourcePool.singleton (model := model n)
        (.oracle UnitarySource.Coordinate.controlled)
      resident := SpacePool.ofCounts [(.quantumSystems 2, 1 + n)]
      auxiliary := SpacePool.ofCounts [(.quantumSystems 2, 1 + n)]
      codeSize := 3 }
  quantumTimeLimit := 1

private lemma space_eq_literal (width : Nat) :
    space width = SpacePool.ofCounts [(.quantumSystems 2, width)] := by
  ext axis
  cases axis <;> simp [space, SpacePool.spacePool_apply_ofCounts]

private lemma code_size (n : Nat) : (code n).size = 3 := by
  have placed : (program n).size = 1 + (circuit n).size :=
    Execution.unitaryOfEqualWires_size _ _ (layout_wires (1 + n)) (circuit n)
  have querySize : (circuit n).size = 1 := rfl
  simp only [code, Circuit.circuit_unitary_size, placed, querySize]

private lemma algorithm_solves (n : Nat) :
    Algorithm.Solves (algorithm n) (problem n) := by
  constructor
  · intro environment U Reference input admitted _initialization
    apply le_of_eq
    symm
    apply (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr
    intro _pair _supported
    trivial
  · intro environment U Reference input admitted _initialization requirement present
    have same : requirement = StateRequirement.unitary (semanticOperator U) :=
      List.mem_singleton.mp present
    subst requirement
    apply StateRequirement.unitary_holds environment (semanticOperator U)
      (program n) ?_
      (Output.all (context (1 + n)) .unit) input
    change environment.quantum = UnitarySource.interpretation U true at admitted
    rw [admitted]
    exact program_matrix U
  · intro environment U Reference input admitted _initialization
    exact AlgorithmRun.restoresBorrowed_unitary_noBorrowed environment rfl rfl
      (program n) (Output.all (context (1 + n)) .unit) input
  · intro _environment _witness _Reference _input _valid _initialization path _supported
    exact le_of_eq (actual_events n path)
  · intro _environment _witness _Reference _input _valid _initialization path _supported
    have bounded := actual_resident n path
    rw [space_eq_literal] at bounded
    exact bounded
  · intro _environment _witness _Reference _input _valid _initialization path _supported
    have bounded := actual_auxiliary n path
    rw [space_eq_literal] at bounded
    exact bounded
  · intro _environment _witness _Reference _input _valid _initialization _path _supported
    apply (Circuit.quantumTime_le_unitDepth _ _).trans
    exact circuit_depth n
  · change (code n).size ≤ 3
    exact (code_size n).le

/-- The actual controlled query solves the independent full-state problem. -/
@[entrypoint] public theorem main (n : Nat) :
    ∃ candidate : Algorithm (model n) (context (1 + n)) (context (1 + n)) .unit,
      Algorithm.Solves candidate (problem n) :=
  ⟨algorithm n, algorithm_solves n⟩

end

end QuantumAlg.GeneralizedPhaseKickback
