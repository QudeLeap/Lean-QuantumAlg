/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.FTQC.Toffoli7T.Realization
public import QuantumAlg.Core.Algorithm.Unitary.Owned
import all QuantumAlg.Primitives.FTQC.Toffoli7T.Realization
import all QuantumAlg.Primitives.FTQC.Toffoli7T.Size
import all QuantumAlg.Primitives.FTQC.Toffoli7T.Resources
import all QuantumAlg.Analysis.FTQC.CliffordT.Word
import QuantumAlg.Core.Base.Accounting.Space.Uniform
import all QuantumAlg.Core.Algorithm.Unitary.Owned

/-! # Complete strict-model execution of the seven-T Toffoli -/

namespace QuantumAlg.FTQC.Toffoli7T

noncomputable section

open CliffordT

private lemma literalEvents_eq :
    ResourcePool.ofCounts (model := .quantum CliffordTGate.model OracleModel.empty)
      [(.gate .t, 7), (.gate .cnot, 6), (.gate .hadamard, 2), (.gate .s, 9)] =
        toffoli7TEvents OracleModel.empty := by
  apply Multiset.ext.mpr
  intro event
  cases event <;> try (rename_i coordinate; cases coordinate)
  all_goals simp [ResourcePool.ofCounts, toffoli7TEvents, ResourcePool.singleton, Letter.event]

private lemma literalSpace_eq :
    SpacePool.ofCounts [(.quantumSystems 2, 3)] =
      SpacePool.ofQuantumLayout (QuantumSignature.qubits 3).canonicalPlacement.layout := by
  exact (SpacePool.spacePool_ofQuantumLayout_uniform_eq_ofCounts 3 2 Fin.val
    Fin.val_injective).symm

/--
**Input.**
- Any joint state of three owned qubits, including entanglement with an external reference.

**Output.**
- The same three qubits after exact Toffoli, with controls zero and one and target two.

**Resource budget.**
- Seven T, six CNOT, two H and nine S instructions; depth at most eighteen.
- Resident and auxiliary space each include the three supplied owned qubits.
- No fresh qubits, additional workspace or classical storage; static size at most 89.

**Success.**
- Exact full-state action with probability one, including the external reference.

**Source.**
- Nielsen and Chuang, Quantum Computation and Quantum Information,
  Chapter 4, Section 4.3, Figure 4.9 (citation-only book credit).
- Each adjoint T is expanded to one T followed by three S instructions.
-/
@[expose] public def problem :
    Problem (.quantum CliffordTGate.model OracleModel.empty)
      (UnitaryExecution.Owned.context (QuantumSignature.qubits 3).canonicalPlacement.layout)
      (UnitaryExecution.Owned.context (QuantumSignature.qubits 3).canonicalPlacement.layout)
      .unit where
  Witness := Unit
  valid := fun _ _ _ => True
  initialization := fun _ _ _ => True
  accepts := fun _ _ _ _ => True
  successLB := fun _ _ => ⟨1, le_rfl⟩
  states := fun _ _ => [StateRequirement.unitary
    (UnitaryExecution.Owned.target toffoliPhysicalOp)]
  resources :=
    { events := ResourcePool.ofCounts
        [(.gate .t, 7), (.gate .cnot, 6), (.gate .hadamard, 2), (.gate .s, 9)]
      resident := SpacePool.ofCounts [(.quantumSystems 2, 3)]
      auxiliary := SpacePool.ofCounts [(.quantumSystems 2, 3)]
      codeSize := 89 }
  quantumTimeLimit := 18

private lemma problem_eq_owned :
    problem = UnitaryExecution.Owned.problem
      (oracles := OracleModel.empty) (fun _ => toffoliPhysicalOp)
      (toffoli7TEvents OracleModel.empty) 18 89 := by
  unfold problem UnitaryExecution.Owned.problem UnitaryExecution.problem
  rw [literalEvents_eq, literalSpace_eq]

/-- A strict Clifford+T algorithm solves the independent complete-state Toffoli problem. -/
@[entrypoint] public theorem main :
    ∃ implementation, Algorithm.Solves (allowAllocation := true) implementation problem := by
  refine ⟨UnitaryExecution.Owned.algorithm (toffoli7TCircuit OracleModel.empty), ?_⟩
  rw [problem_eq_owned]
  exact UnitaryExecution.Owned.main (fun _ => toffoliPhysicalOp)
    (toffoli7TEvents OracleModel.empty) 18 89 (toffoli7TCircuit OracleModel.empty)
    (toffoli7T OracleModel.empty).matrix_eq
    (le_of_eq (toffoli7T_eventCost OracleModel.empty))
    (le_of_eq (toffoli7T_eventDepth OracleModel.empty)) (by rw [toffoli7TCircuit_size])

end

end QuantumAlg.FTQC.Toffoli7T
