/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm
public import QuantumAlg.Core.Execution.Owned.Qubits
public import QuantumAlg.Components.GateModel.Algorithm
public import QuantumAlg.Primitives.MAU.Multiplication.Accumulate.Gidney.Semantics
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
import all QuantumAlg.Primitives.MAU.Multiplication.Accumulate.Gidney.Semantics
import all QuantumAlg.Primitives.MAU.Multiplication.Accumulate.Gidney.NativeResources

/-! # The original two-word modular multiply-accumulate execution -/

namespace QuantumAlg.MAU.Multiplication.Accumulate.Gidney

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

open Execution.OwnedQubits

lemma supplied_wires (width : Nat) :
    (QubitLayout.canonical (encoding width).width).toQuantum.wires =
      (context (2 * width)).quantumLayout.wires := by
  rw [(gidneyAccumulate_interface width).1]
  exact Execution.OwnedQubits.canonical_wires (2 * width)

def nativeOperator (width : Nat) (modulus : Fin (2 ^ width + 1))
    (coefficient : Nat) : UnitaryOperator (context (2 * width)).register :=
  UnitaryOperator.reindex
    (Execution.basisOfEqualWires
      (QubitLayout.canonical (encoding width).width).toQuantum
      (context (2 * width)).quantumLayout (supplied_wires width))
    (UnitaryOperator.reindex
      (QubitLayout.canonical (encoding width).width).basisEquiv.symm
      (wordAccumulateOperator width modulus coefficient))

def nativeProgram (width : Nat) (modulus : Fin (2 ^ width + 1))
    (coefficient : Nat) :
    UnitaryCircuit AlgorithmGate.model .empty (context (2 * width)).quantumLayout :=
  Execution.unitaryOfEqualWires
    (QubitLayout.canonical (encoding width).width).toQuantum
    (context (2 * width)).quantumLayout (supplied_wires width)
      (program width modulus coefficient)

lemma nativeProgram_matrix {environment : OracleModel.empty.Interpretation}
    (width : Nat) (modulus : Fin (2 ^ width + 1))
    (coefficient : Nat) :
    (nativeProgram width modulus coefficient).matrix environment =
      nativeOperator width modulus coefficient := by
  unfold nativeOperator
  have sourceMatrix : (program width modulus coefficient).matrix environment =
      UnitaryOperator.reindex
        (QubitLayout.canonical (encoding width).width).basisEquiv.symm
          (wordAccumulateOperator width modulus coefficient) := by
    have binary := congrArg
      (UnitaryOperator.reindex
        (QubitLayout.canonical (encoding width).width).basisEquiv.symm)
      (gidneyAccumulate_matrix (environment := environment) width modulus coefficient)
    change UnitaryOperator.reindex
        (QubitLayout.canonical (encoding width).width).basisEquiv.symm
          (UnitaryOperator.reindex
            (QubitLayout.canonical (encoding width).width).basisEquiv
            ((program width modulus coefficient).matrix environment)) = _ at binary
    rw [UnitaryOperator.unitaryOperator_reindex_cancel] at binary
    exact binary
  rw [nativeProgram, Execution.unitaryOfEqualWires_matrix, sourceMatrix]

def code (width : Nat) (modulus : Fin (2 ^ width + 1)) (coefficient : Nat) :
    Circuit (.quantum AlgorithmGate.model .empty)
      (context (2 * width)) (context (2 * width)) :=
  .unitary (nativeProgram width modulus coefficient)

/-- Execute the actual two-word circuit and explicitly retain its complete live output. -/
public def algorithm (width : Nat) (modulus : Fin (2 ^ width + 1)) (coefficient : Nat) :
    Algorithm (.quantum AlgorithmGate.model .empty)
      (context (2 * width)) (context (2 * width)) .unit where
  run :=
    { code := code width modulus coefficient
      output := Output.all (context (2 * width)) .unit }

/-- The public run retains the complete supplied two-word context. -/
public lemma gidneyAccumulate_output_listing (width : Nat)
    (modulus : Fin (2 ^ width + 1)) (coefficient : Nat) :
    (algorithm width modulus coefficient).run.output.listing = (context (2 * width)).keys := (rfl)

end

end QuantumAlg.MAU.Multiplication.Accumulate.Gidney
