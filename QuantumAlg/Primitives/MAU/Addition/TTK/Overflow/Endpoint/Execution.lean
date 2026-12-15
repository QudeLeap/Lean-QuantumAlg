/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm
public import QuantumAlg.Core.Execution.Owned.Qubits
public import QuantumAlg.Components.GateModel.Algorithm
public import QuantumAlg.Primitives.MAU.Addition.TTK.Overflow.Semantics
import all QuantumAlg.Core.Algorithm.AlgorithmRun
import all QuantumAlg.Core.Algorithm.Problem
import all QuantumAlg.Core.Algorithm.Solves
import all QuantumAlg.Core.Algorithm.Unitary.Requirement
import all QuantumAlg.Core.Execution.Owned.Qubits
import all QuantumAlg.Core.Execution.Borrowed.Empty
import all QuantumAlg.Core.Execution.Output
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Base.Gate.Unitary.Reindex
import all QuantumAlg.Core.Algorithm.Unitary.Borrowed
import all QuantumAlg.Primitives.MAU.Addition.TTK.Overflow.Semantics
import all QuantumAlg.Primitives.MAU.Addition.TTK.Resources

/-! # Actual native TTK overflow execution -/

namespace QuantumAlg.MAU.Addition.TTK.Overflow

open QuantumAlg.MAU.Addition.TTK

noncomputable section

variable {interpretation : OracleModel.empty.Interpretation}

local instance {α : Type} : DecidableEq α := Classical.decEq α

open Execution.OwnedQubits

private def semanticOperator (width : Nat) :
    UnitaryOperator (context (width + width + 1)).register :=
  UnitaryOperator.reindex (basisEquiv (width + width + 1)).symm (overflowOperator width)

private lemma supplied_wires (width : Nat) :
    (QubitLayout.canonical (overflowEncoding width).width).toQuantum.wires =
      (context (width + width + 1)).quantumLayout.wires := by
  rw [ttkOverflowEncoding_width, two_mul]
  exact Execution.OwnedQubits.canonical_wires (width + width + 1)

private def program (width : Nat) :
    UnitaryCircuit AlgorithmGate.model .empty
      (context (width + width + 1)).quantumLayout :=
  Execution.unitaryOfEqualWires
    (QubitLayout.canonical (overflowEncoding width).width).toQuantum
    (context (width + width + 1)).quantumLayout (supplied_wires width)
      (overflowProgram width)

private lemma program_matrix (width : Nat) :
    ((program width).matrix interpretation) = semanticOperator width := by
  unfold semanticOperator
  have sourceMatrix : ((overflowProgram width).matrix interpretation) =
      UnitaryOperator.reindex
        (QubitLayout.canonical (overflowEncoding width).width).basisEquiv.symm
          (overflowOperator width) := by
    have binary := congrArg
      (UnitaryOperator.reindex
        (QubitLayout.canonical (overflowEncoding width).width).basisEquiv.symm)
      (ttkOverflow_matrix (environment := interpretation) width)
    change UnitaryOperator.reindex
        (QubitLayout.canonical (overflowEncoding width).width).basisEquiv.symm
          (UnitaryOperator.reindex
            (QubitLayout.canonical (overflowEncoding width).width).basisEquiv
            ((overflowProgram width).matrix interpretation)) = _ at binary
    rw [UnitaryOperator.unitaryOperator_reindex_cancel] at binary
    exact binary
  rw [program, Execution.unitaryOfEqualWires_matrix, sourceMatrix]
  apply Subtype.ext
  ext row column
  rfl

private def code (width : Nat) :
    Circuit (.quantum AlgorithmGate.model .empty)
      (context (width + width + 1)) (context (width + width + 1)) :=
  .unitary (program width)

/-- Execute the literal overflow ripple and retain both operands and the XOR output. -/
public def algorithm (width : Nat) :
    Algorithm (.quantum AlgorithmGate.model .empty)
      (context (width + width + 1)) (context (width + width + 1)) .unit where
  run := { code := code width, output := Output.all (context (width + width + 1)) .unit }

end

end QuantumAlg.MAU.Addition.TTK.Overflow
