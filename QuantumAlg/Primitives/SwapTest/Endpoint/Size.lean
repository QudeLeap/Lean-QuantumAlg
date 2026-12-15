/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.SwapTest.Endpoint.Execution
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Primitives.SwapTest.Endpoint.Execution
import all QuantumAlg.Primitives.SwapTest.Execution
import all QuantumAlg.Primitives.SwapTest.Construction
import all QuantumAlg.Primitives.SwapTest.Specification
import all QuantumAlg.Primitives.HadamardTest.Endpoint.Size
import all QuantumAlg.Components.Gates.Swap.Controlled.Register
import all QuantumAlg.Components.Gates.Swap.Controlled.Physical
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size

/-! # Static syntax size and literal space of the complete native SWAP test -/

namespace QuantumAlg.SwapTest

open Execution UnitaryCircuit
open Gate.ControlledRegisterSwap

noncomputable section

private lemma pairCircuit_size (width : Nat) (index : Fin width) :
    (pairCircuit .empty width index).size = 7 := by
  unfold pairCircuit Gate.ControlledSwap.circuitAt
  rw [unitaryCircuit_placeAt_size]
  rfl

private lemma sequence_size (width : Nat) (indices : List (Fin width)) :
    (Gate.ControlledRegisterSwap.sequence .empty width indices).size = 8 * indices.length + 1 := by
  induction indices with
  | nil => rfl
  | cons index rest ih =>
      rw [Gate.ControlledRegisterSwap.sequence, unitaryCircuit_seq_size, pairCircuit_size, ih,
        List.length_cons]
      omega

private lemma sourceCircuit_size (width : Nat) :
    (sourceCircuit width).size = 8 * width + 6 := by
  have boundarySize : (boundary width).size = 1 := rfl
  simp only [sourceCircuit, unitaryCircuit_seq_size, boundarySize,
    Gate.ControlledRegisterSwap.circuit, unitaryCircuit_macroCall_size, sequence_size,
    List.length_finRange]
  omega

/-- Count the complete actual circuit, including each stored controlled-swap placement. -/
lemma code_size (width : Nat) : (code width).size = 8 * width + 16 := by
  have placed : (nativeProgram width).size = 1 + (sourceCircuit width).size :=
    unitaryOfEqualWires_size _ _ (OwnedQubitPrefix.post_canonical_wires 1 (width + width))
      (sourceCircuit width)
  have readoutSize : (readoutCode width).size = 3 := rfl
  simp only [code, beforeMeasurement, OwnedQubitPrefix.prepareCode, Circuit.circuit_seq_size,
    Circuit.circuit_prepareZero_size, Circuit.circuit_unitary_size, Circuit.circuit_retain_size,
    placed, sourceCircuit_size, readoutSize]
  omega

/-- The original two-word frame uses the same one-bit readout as the Hadamard test. -/
lemma spaceBudget_eq_literal (width : Nat) :
    spaceBudget width =
      SpacePool.ofCounts [(.classicalBits, 1), (.quantumSystems 2, 1 + (width + width))] :=
  HadamardTest.spaceBudget_eq_literal (width + width)

/-- The common-control native pairs and the measured ancilla are charged at every width. -/
public lemma algorithm_codeSize (width : Nat) :
    (algorithm width).run.code.size = 8 * width + 16 := by
  exact code_size width

end

end QuantumAlg.SwapTest
