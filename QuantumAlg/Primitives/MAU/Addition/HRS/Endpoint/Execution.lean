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

/-! # Original execution and full-frame operator for one-dirty constant addition -/

namespace QuantumAlg.MAU.Addition.HRS

noncomputable section

variable {interpretation : OracleModel.empty.Interpretation}

open Execution.OwnedBorrowedQubits

local instance {α : Type} : DecidableEq α := Classical.decEq α

def nativeOperator (width : Nat) (constant : Fin (2 ^ width)) :
    UnitaryOperator (context width 1).register :=
  wordOperator width 1 (wordTranslation width constant.val)

lemma supplied_wires (width : Nat) :
    (QubitLayout.canonical (oneDirtyEncoding width).width).toQuantum.wires =
      (context width 1).quantumLayout.wires := by
  rw [show (oneDirtyEncoding width).width = width + 1 by rfl]
  change (wordLayout (width + 1)).toQuantumLayout.wires =
    (context width 1).quantumLayout.wires
  exact context_wires width 1

def nativeProgram (width : Nat) (constant : Fin (2 ^ width)) :
    UnitaryCircuit AlgorithmGate.model .empty (context width 1).quantumLayout :=
  Execution.unitaryOfEqualWires
    (QubitLayout.canonical (oneDirtyEncoding width).width).toQuantum
    (context width 1).quantumLayout (supplied_wires width)
      (oneDirtyProgram width constant)

def sourceContextEquiv (width : Nat) :
    (Qubits (width + 1)).Index ≃ (context width 1).register.Index :=
  let transport :
      (QubitLayout.canonical (oneDirtyEncoding width).width).toQuantum.register.Index ≃
        (context width 1).register.Index :=
    Execution.basisOfEqualWires
      (QubitLayout.canonical (oneDirtyEncoding width).width).toQuantum
      (context width 1).quantumLayout (supplied_wires width)
  (QubitLayout.canonical (oneDirtyEncoding width).width).basisEquiv.symm.trans transport

set_option maxHeartbeats 500000 in
-- Reducing the transported basis equivalence requires unfolding both canonical layouts.
lemma sourceContextEquiv_eq (width : Nat) :
    sourceContextEquiv width = (basisEquiv width 1).symm := by
  rfl

set_option maxHeartbeats 1000000 in
-- Reindex cancellation expands the source circuit's full matrix equality.
lemma sourceProgram_matrix (width : Nat) (constant : Fin (2 ^ width)) :
    ((oneDirtyProgram width constant).matrix interpretation) =
      UnitaryOperator.reindex
        (QubitLayout.canonical (oneDirtyEncoding width).width).basisEquiv.symm
        (oneDirtyOperator width constant) := by
  have actual := hrsOneDirty_matrix (environment := interpretation) width constant
  change UnitaryOperator.reindex
      (QubitLayout.canonical (oneDirtyEncoding width).width).basisEquiv
      ((oneDirtyProgram width constant).matrix interpretation) =
        oneDirtyOperator width constant at actual
  rw [← actual]
  exact (UnitaryOperator.unitaryOperator_reindex_cancel
    (QubitLayout.canonical (oneDirtyEncoding width).width).basisEquiv
    ((oneDirtyProgram width constant).matrix interpretation)).symm

set_option maxHeartbeats 1500000 in
-- Composing the two layout transports normalizes a proof-dependent basis equivalence.
lemma nativeProgram_matrix (width : Nat) (constant : Fin (2 ^ width)) :
    ((nativeProgram width constant).matrix interpretation) = nativeOperator width constant := by
  change ((nativeProgram width constant).matrix interpretation) =
    UnitaryOperator.reindex (wordBinaryEquiv width 1).symm
      (oneDirtyOperator width constant)
  rw [← basisEquiv_eq_wordBinaryEquiv width 1]
  rw [nativeProgram, Execution.unitaryOfEqualWires_matrix, sourceProgram_matrix]
  calc
    UnitaryOperator.reindex
        (Execution.basisOfEqualWires
          (QubitLayout.canonical (oneDirtyEncoding width).width).toQuantum
          (context width 1).quantumLayout (supplied_wires width))
        (UnitaryOperator.reindex
          (QubitLayout.canonical (oneDirtyEncoding width).width).basisEquiv.symm
          (oneDirtyOperator width constant)) =
      UnitaryOperator.reindex (sourceContextEquiv width)
        (oneDirtyOperator width constant) :=
      UnitaryOperator.unitaryOperator_reindex_trans _ _ _
    _ = UnitaryOperator.reindex (basisEquiv width 1).symm
        (oneDirtyOperator width constant) := by
      apply congrArg (fun equivalence =>
        UnitaryOperator.reindex equivalence (oneDirtyOperator width constant))
      exact sourceContextEquiv_eq width

def code (width : Nat) (constant : Fin (2 ^ width)) :
    Circuit (.quantum AlgorithmGate.model .empty) (context width 1) (context width 1) :=
  .unitary (nativeProgram width constant)

/-- Execute the actual adder and retain both the owned word and borrowed bit in complete Output. -/
public def algorithm (width : Nat) (constant : Fin (2 ^ width)) :
    Algorithm (.quantum AlgorithmGate.model .empty)
      (context width 1) (context width 1) .unit where
  run := { code := code width constant, output := Output.all (context width 1) .unit }

/-- The public execution explicitly retains every owned and borrowed live entry. -/
public lemma hrsOneDirty_output_listing (width : Nat) (constant : Fin (2 ^ width)) :
    (algorithm width constant).run.output.listing = (context width 1).keys := (rfl)

end
end QuantumAlg.MAU.Addition.HRS
