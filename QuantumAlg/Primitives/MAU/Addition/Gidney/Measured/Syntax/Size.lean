/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size
import all QuantumAlg.Components.Encoded.BitGates.Hadamard
import all QuantumAlg.Components.Encoded.BitGates.MeasuredUncompute.Branch
import all QuantumAlg.Components.Encoded.BitGates.MeasuredUncompute.Placement
import all QuantumAlg.Components.Encoded.BitGates.PauliZ
import all QuantumAlg.Components.QuditShift.Qubit
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Circuit.Switch.Size
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Core.Execution.Selected.FiniteUnitary
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Syntax
import Lean.Elab.Tactic.Omega

/-! # Static size of the existing placed measured arithmetic word -/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Instruction

open Execution

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {records : Nat}

/-- Count both static correction arms of a vent or a retained phase. -/
def sizeLimit : Instruction encoding records → Nat
  | .native gates => 2 * gates.length + 3
  | .vent _ _ => 13
  | .phase _ _ => 7

/-- Keep the composed native word's sequential nodes and final identity. -/
def wordSize : List (Instruction encoding records) → Nat
  | [] => 1
  | head :: tail => 1 + head.sizeLimit + wordSize tail

variable {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

private lemma selected_size_le {dimension : ℕ+} (input : CInputRef ctx (.finite dimension))
    (program : Fin dimension → UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout)
    (bound : Nat) (bounded : ∀ index, (program index).size ≤ bound) :
    (Circuit.finiteSelectedUnitary (operations := operations) (classicalOracles := services)
      (allowAllocation := false) input program).size ≤
      (dimension : Nat) - 1 + dimension * (1 + bound) := by
  let arms (index : Fin dimension) :
      Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false :=
    .unitary (program index)
  have fit (index : Fin dimension) : (arms index).size ≤ 1 + bound := by
    change 1 + (program index).size ≤ 1 + bound
    exact Nat.add_le_add_left (bounded index) 1
  exact Circuit.switch_size_le input arms (1 + bound) fit

private lemma vent_size_le (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (target : EncodedBit encoding) (output : CWriteRef ctx
      (.finite (ctx.quantumLayout.wire
        (EncodedBit.MeasuredUncompute.placedWire target physical ctx sameWires)).dimension)) :
    (EncodedBit.MeasuredUncompute.placedCircuit (oracles := oracles) target physical ctx
      sameWires output operations services false).size ≤ 13 := by
  let wire := EncodedBit.MeasuredUncompute.placedWire target physical ctx sameWires
  let dimension := (ctx.quantumLayout.wire wire).dimension
  have two : (dimension : Nat) = 2 :=
    congrArg PNat.val (EncodedBit.MeasuredUncompute.placedWire_qubit target physical ctx sameWires)
  let programs := EncodedBit.MeasuredUncompute.placedCorrection
    (oracles := oracles) target physical ctx sameWires
  have small (outcome : Fin dimension) : (programs outcome).size ≤ 2 := by
    dsimp only [programs]
    rw [EncodedBit.MeasuredUncompute.placedCorrection, unitaryOfEqualWires_size]
    unfold EncodedBit.MeasuredUncompute.correction QuditShift.qubitShiftCircuit
    split <;> exact le_rfl
  have selected := selected_size_le (operations := operations) (services := services)
    (.storage output.toCStorageRef) programs 2 small
  have correction : (Circuit.finiteSelectedUnitary (operations := operations)
      (classicalOracles := services) (allowAllocation := false)
        (.storage output.toCStorageRef) programs).size ≤ 7 :=
    selected.trans_eq (show (dimension : Nat) - 1 + dimension * (1 + 2) = 7 by rw [two])
  have hadamard :
      (EncodedBit.MeasuredUncompute.placedHadamard (oracles := oracles)
        target physical ctx sameWires).size = 2 :=
    unitaryOfEqualWires_size physical.toQuantum ctx.quantumLayout sameWires
      (target.hadamard physical oracles)
  rw [EncodedBit.MeasuredUncompute.placedCircuit, Circuit.circuit_seq_size,
    Circuit.circuit_seq_size, Circuit.circuit_unitary_size, hadamard,
    Circuit.circuit_measureZ_size]
  change 1 + 3 + (1 + 1 +
    (Circuit.finiteSelectedUnitary (operations := operations) (classicalOracles := services)
      (allowAllocation := false) (.storage output.toCStorageRef) programs).size) ≤ 13
  omega

/-- The existing decoded instruction fits its independent stored syntax allowance. -/
lemma circuit_size_le (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin records → CWriteRef ctx (.finite 2))
    (instruction : Instruction encoding records) :
    (instruction.circuit (oracles := oracles) (operations := operations) (services := services)
      physical sameWires output).size ≤ instruction.sizeLimit := by
  cases instruction with
  | native gates =>
      rw [circuit, sizeLimit, Circuit.circuit_unitary_size, unitaryOfEqualWires_size,
        EncodedBit.GateSpec.gateSpec_programList_size]
      omega
  | vent target record =>
      exact vent_size_le physical sameWires target _
  | phase target record =>
      let programs := placedPhaseProgram (oracles := oracles) physical sameWires target
      have small (outcome : Fin 2) : (programs outcome).size ≤ 2 := by
        dsimp only [programs]
        rw [placedPhaseProgram, unitaryOfEqualWires_size]
        unfold phaseProgram
        split <;> exact le_rfl
      exact selected_size_le (operations := operations) (services := services)
        (.storage (output record).toCStorageRef) programs 2 small

/-- The complete word includes every stored instruction, connector and terminal identity. -/
lemma wordCircuit_size_le (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin records → CWriteRef ctx (.finite 2))
    (word : List (Instruction encoding records)) :
    (wordCircuit (oracles := oracles) (operations := operations) (services := services)
      physical sameWires output word).size ≤ wordSize word := by
  induction word with
  | nil => exact le_rfl
  | cons head tail ih =>
      simp only [wordCircuit, wordSize, Circuit.circuit_seq_size]
      have first := circuit_size_le (oracles := oracles) (operations := operations)
        (services := services) physical sameWires output head
      exact Nat.add_le_add (Nat.add_le_add_left first 1) ih

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Instruction
