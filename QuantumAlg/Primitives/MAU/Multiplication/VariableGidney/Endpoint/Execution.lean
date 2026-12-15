/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm
public import QuantumAlg.Components.GateModel.Algorithm
public import QuantumAlg.Core.Execution.Owned.Qubits
public import QuantumAlg.Primitives.MAU.Multiplication.VariableGidney.Semantics
import all QuantumAlg.Core.Algorithm.AlgorithmRun
import all QuantumAlg.Core.Algorithm.Problem
import all QuantumAlg.Core.Algorithm.Solves
import all QuantumAlg.Core.Algorithm.Unitary.Requirement
import all QuantumAlg.Core.Execution.Owned.Qubits
import all QuantumAlg.Core.Execution.Borrowed.Empty
import all QuantumAlg.Core.Execution.Output
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Base.Gate.Unitary.Reindex
import all QuantumAlg.Core.Algorithm.Unitary.Borrowed
import all QuantumAlg.Primitives.MAU.Multiplication.VariableGidney.Semantics
import all QuantumAlg.Primitives.MAU.Multiplication.VariableGidney.Resources

/-! # The original three-word unitary execution -/

namespace QuantumAlg.MAU.Multiplication.VariableGidney

noncomputable section

open Execution.OwnedQubits

local instance {α : Type} : DecidableEq α := Classical.decEq α

lemma supplied_wires (width : Nat) :
    (QubitLayout.canonical (encoding width).width).toQuantum.wires =
      (context (3 * width)).quantumLayout.wires := by
  rw [(variableGidney_interface width).1]
  exact Execution.OwnedQubits.canonical_wires (3 * width)

def nativeOperator (width : Nat) (modulus : Fin (2 ^ width + 1)) :
    UnitaryOperator (context (3 * width)).register :=
  UnitaryOperator.reindex
    (Execution.basisOfEqualWires
      (QubitLayout.canonical (encoding width).width).toQuantum
      (context (3 * width)).quantumLayout (supplied_wires width))
    (UnitaryOperator.reindex
      (QubitLayout.canonical (encoding width).width).basisEquiv.symm
      (wordVariableOperator width modulus))

def nativeProgram (width : Nat) (modulus : Fin (2 ^ width + 1)) :
    UnitaryCircuit AlgorithmGate.model .empty (context (3 * width)).quantumLayout :=
  Execution.unitaryOfEqualWires
    (QubitLayout.canonical (encoding width).width).toQuantum
    (context (3 * width)).quantumLayout (supplied_wires width)
      (program width modulus)

lemma native_matrix {environment : OracleModel.empty.Interpretation}
    (width : Nat) (modulus : Fin (2 ^ width + 1)) :
    (nativeProgram width modulus).matrix environment = nativeOperator width modulus := by
  unfold nativeOperator
  have sourceMatrix : (program width modulus).matrix environment =
      UnitaryOperator.reindex
        (QubitLayout.canonical (encoding width).width).basisEquiv.symm
          (wordVariableOperator width modulus) := by
    have binary := congrArg
      (UnitaryOperator.reindex
        (QubitLayout.canonical (encoding width).width).basisEquiv.symm)
      (variableGidney_matrix (environment := environment) width modulus)
    change UnitaryOperator.reindex
        (QubitLayout.canonical (encoding width).width).basisEquiv.symm
          (UnitaryOperator.reindex
            (QubitLayout.canonical (encoding width).width).basisEquiv
            ((program width modulus).matrix environment)) = _ at binary
    rw [UnitaryOperator.unitaryOperator_reindex_cancel] at binary
    exact binary
  rw [nativeProgram, Execution.unitaryOfEqualWires_matrix, sourceMatrix]

def code (width : Nat) (modulus : Fin (2 ^ width + 1)) :
    Circuit (.quantum AlgorithmGate.model .empty)
      (context (3 * width)) (context (3 * width)) :=
  .unitary (nativeProgram width modulus)

/-- Execute the actual three-word circuit and retain its complete output. -/
public def algorithm (width : Nat) (modulus : Fin (2 ^ width + 1)) :
    Algorithm (.quantum AlgorithmGate.model .empty)
      (context (3 * width)) (context (3 * width)) .unit where
  run := { code := code width modulus, output := Output.all (context (3 * width)) .unit }

end

end QuantumAlg.MAU.Multiplication.VariableGidney
