/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.ResultWidth
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Placement.Bank
import all QuantumAlg.Primitives.ZReset.Bank.Parallel.Program
import all QuantumAlg.Core.Execution.Measurement.Sequence
import all QuantumAlg.Core.Algorithm.ClassicalOp.Finite.Bits
import all QuantumAlg.Components.Classical.Model.BitWord.Execution

/-! # Original fixed readout, packing and reset of the reusable short-DLP bank -/

namespace QuantumAlg.ShortDLP.CompiledMAU.RuntimeRound.Fixed

noncomputable section

/-- Concrete arithmetic and native bit/word processing, with no oracle service. -/
abbrev model : ExecutionModel := .quantum AlgorithmGate.model .empty BitWord.model

variable {ctx : RuntimeCtx .quantum} (m ell width : Nat)
  (sameWires : ctx.quantumWires = (runtimeLayout m ell width).wires)

/-- Original measured logical positions, transported through the actual bank's wire records. -/
def measuredWire (index : Fin (resultBits m ell width)) : Fin ctx.systemCount :=
  RuntimePlacement.wireEquiv m ell width sameWires
    ((ShortDLP.measurement (registerParameters m ell width)).logical_idx index)

/-- Each measured position is the same actual dimension-two source wire. -/
lemma shortDLP_runtimeMeasuredWire_dimension (index : Fin (resultBits m ell width)) :
    (ctx.quantumLayout.wire (measuredWire m ell width sameWires index)).dimension = 2 :=
  RuntimePlacement.shortDLP_runtimePlacement_qubits m ell width sameWires _

/-- A source measurement writes directly to its designated existing finite register. -/
def readout (cells : Fin (resultBits m ell width) → CWriteRef ctx (.finite 2))
    (index : Fin (resultBits m ell width)) : ZReadout ctx where
  wire := measuredWire m ell width sameWires index
  output := by
    rw [shortDLP_runtimeMeasuredWire_dimension]
    exact cells index

/-- The actual single-wire Z instructions preserve the original source outcome order. -/
def readouts (cells : Fin (resultBits m ell width) → CWriteRef ctx (.finite 2)) :
    List (ZReadout ctx) := List.ofFn (readout m ell width sameWires cells)

/-- The packing instruction reads precisely those actual per-wire finite result cells. -/
def packing (cells : Fin (resultBits m ell width) → CWriteRef ctx (.finite 2))
    (result : CWriteRef ctx (.bits (resultBits m ell width))) :
    ClassicalOp (.fixedVector (resultBits m ell width) (.finite 2))
      (.bits (resultBits m ell width)) ctx ctx :=
  .packFiniteBits (resultBits m ell width) ctx
    (.fixedVector fun index => .storage (cells index).toCStorageRef) result

/-- Reset and actual X reload return the same bank to its original source seed. -/
def resetReload (N : Nat) : Circuit model ctx ctx :=
  .seq (ZReset.BankParallel.code
    (RuntimePlacement.shortDLP_runtimePlacement_qubits m ell width sameWires) BitWord.model)
    (.unitary (RuntimePlacement.reloadProgram m ell width sameWires N))

/-- The constructed Z list has exactly the original source measurement width. -/
lemma shortDLP_runtimeReadouts_length
    (cells : Fin (resultBits m ell width) → CWriteRef ctx (.finite 2)) :
    (readouts m ell width sameWires cells).length = resultBits m ell width :=
  List.length_ofFn

/-- Every actual Z instruction uses the dimension-two native coordinate. -/
lemma shortDLP_runtimeReadouts_qubits
    (cells : Fin (resultBits m ell width) → CWriteRef ctx (.finite 2))
    (item : ZReadout ctx) (present : item ∈ readouts m ell width sameWires cells) :
    (ctx.quantumLayout.wire item.wire).dimension = 2 := by
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp present
  exact shortDLP_runtimeMeasuredWire_dimension m ell width sameWires index

end

end QuantumAlg.ShortDLP.CompiledMAU.RuntimeRound.Fixed
