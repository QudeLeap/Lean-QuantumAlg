/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm
public import QuantumAlg.Core.Execution.Owned.Qubits
public import QuantumAlg.Components.GateModel.Algorithm
public import QuantumAlg.Primitives.MAU.Addition.TTK.Low.Semantics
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
import all QuantumAlg.Primitives.MAU.Addition.TTK.Low.Semantics
import all QuantumAlg.Primitives.MAU.Addition.TTK.Resources
import all QuantumAlg.Primitives.MAU.Addition.TTK.Parallel

/-! # Actual native TTK low execution -/

namespace QuantumAlg.MAU.Addition.TTK.Low

open QuantumAlg.MAU.Addition.TTK

noncomputable section

variable {interpretation : OracleModel.empty.Interpretation}

local instance {α : Type} : DecidableEq α := Classical.decEq α

open Execution.OwnedQubits

private def semanticOperator (width : Nat) : UnitaryOperator (context (width + width)).register :=
  UnitaryOperator.reindex (basisEquiv (width + width)).symm (lowOperator width)

private lemma supplied_wires (width : Nat) :
    (QubitLayout.canonical (encoding width).width).toQuantum.wires =
      (context (width + width)).quantumLayout.wires := by
  rw [ttkEncoding_width, two_mul]
  exact Execution.OwnedQubits.canonical_wires (width + width)

private def program (width : Nat) :
    UnitaryCircuit AlgorithmGate.model .empty (context (width + width)).quantumLayout :=
  Execution.unitaryOfEqualWires
    (QubitLayout.canonical (encoding width).width).toQuantum
    (context (width + width)).quantumLayout (supplied_wires width)
      (parallelLowRippleProgram width)

private lemma program_matrix (width : Nat) :
    ((program width).matrix interpretation) = semanticOperator width := by
  unfold semanticOperator
  have sourceMatrix : ((lowRippleProgram width).matrix interpretation) =
      UnitaryOperator.reindex
        (QubitLayout.canonical (encoding width).width).basisEquiv.symm
          (lowOperator width) := by
    have binary := congrArg
      (UnitaryOperator.reindex
        (QubitLayout.canonical (encoding width).width).basisEquiv.symm)
      (ttkLowRipple_matrix (environment := interpretation) width)
    change UnitaryOperator.reindex
        (QubitLayout.canonical (encoding width).width).basisEquiv.symm
          (UnitaryOperator.reindex
            (QubitLayout.canonical (encoding width).width).basisEquiv
            ((lowRippleProgram width).matrix interpretation)) = _ at binary
    rw [UnitaryOperator.unitaryOperator_reindex_cancel] at binary
    exact binary
  rw [program, Execution.unitaryOfEqualWires_matrix,
    ttkParallelLowRipple_matrix, sourceMatrix]
  apply Subtype.ext
  ext row column
  rfl

private def code (width : Nat) :
    Circuit (.quantum AlgorithmGate.model .empty)
      (context (width + width)) (context (width + width)) :=
  .unitary (program width)

/-- Execute the physically rescheduled low-word ripple and retain both supplied operands. -/
public def algorithm (width : Nat) :
    Algorithm (.quantum AlgorithmGate.model .empty)
      (context (width + width)) (context (width + width)) .unit where
  run := { code := code width, output := Output.all (context (width + width)) .unit }

end

end QuantumAlg.MAU.Addition.TTK.Low
