/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Streaming.Records
import all QuantumAlg.Components.Encoded.BitGates.MeasuredUncompute.Placement.Resources
import all QuantumAlg.Core.Execution.Circuit.Allocation
import all QuantumAlg.Core.Execution.Circuit.Switch.Size
import all QuantumAlg.Core.Execution.Circuit.Weighted

/-!
# Independent resources of the actual stored-offset streaming prefix

These bounds inspect the same stored program on every path. Native words pay
for their real gates; each physical vent includes H, measurement, and its
selected reset. Static size counts both stored bit arms, both reset outcomes,
and every placement. The complete caller context includes all record cells.
The bounds concern the streaming prefix only, before final carry disposal and
phase correction; they are not complete modular multiplication allowances.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Streaming

noncomputable section

open Execution EncodedBit
open scoped BigOperators

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

private lemma native_count (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (gates : List (GateSpec encoding)) :
    ((native (oracles := oracles) physical sameWires gates).eventTrace
      operations services).length = gates.length := by
  induction gates with
  | nil => rfl
  | cons gate rest ih =>
      change (((gate.program physical oracles).eventTrace operations services) ++
        ((native physical sameWires rest).eventTrace operations services)).length = rest.length + 1
      rw [List.length_append]
      have head : ((gate.program physical oracles).eventTrace operations services).length = 1 := by
        cases gate <;> rfl
      rw [head, ih, Nat.add_comm]

private lemma bit_count (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (index : Fin width)
    (whenTrue whenFalse : List (GateSpec encoding)) (bound : Nat)
    (trueBound : whenTrue.length ≤ bound) (falseBound : whenFalse.length ≤ bound)
    (path : (bitChoice (oracles := oracles) (operations := operations) (services := services)
      physical sameWires source index whenTrue whenFalse).Path) :
    ((bitChoice physical sameWires source index whenTrue whenFalse).eventTrace path).length ≤
      bound := by
  cases path with
  | inl chosen => exact (native_count physical sameWires whenTrue).le.trans trueBound
  | inr chosen => exact (native_count physical sameWires whenFalse).le.trans falseBound

private lemma compute_length (layout : Layout encoding width) (wide : 2 ≤ width)
    (index : Fin (width - 1)) (bit : Bool) :
    (computeGates layout wide index bit).length ≤ 3 := by
  unfold computeGates
  dsimp only
  split <;> cases bit <;> simp [affineToffoliGates]

/-- Every actual carry stage has at most three quantum events, including the real reset. -/
lemma atomCode_eventCount (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (atom : Atom width)
    (path : (atomCode (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires source output atom).Path) :
    ((atomCode layout wide physical sameWires source output atom).eventTrace path).length ≤ 3 := by
  cases atom with
  | compute index =>
      exact bit_count physical sameWires source (carryPosition index) _ _ 3
        (compute_length layout wide index true) (compute_length layout wide index false) path
  | extract index =>
      refine (native_count physical sameWires (layout.extractCarryGates index)).le.trans ?_
      unfold Layout.extractCarryGates
      split <;> simp
  | finish index =>
      exact bit_count physical sameWires source (carryPosition index) _ _ 3 (by change 1 ≤ 3; omega)
        (by change 0 ≤ 3; omega) path
  | vent index positive =>
      have alternatives := MeasuredUncompute.placedCircuit_eventTrace_cases
        (oracles := oracles) (layout.carryHelper index.val) physical ctx sameWires
        (Instruction.finiteOutput (MeasuredUncompute.placedWire_qubit
          (layout.carryHelper index.val) physical ctx sameWires)
          (output ⟨index.val - 1, by omega⟩)) path
      rcases alternatives with first | second
      · change ((MeasuredUncompute.placedCircuit _ _ _ _ _ _ _ _).eventTrace path).length ≤ 3
        rw [first]
        simp only [List.length_cons, List.length_nil]
        omega
      · change ((MeasuredUncompute.placedCircuit _ _ _ _ _ _ _ _).eventTrace path).length ≤ 3
        rw [second]
        simp only [List.length_cons, List.length_nil]
        omega

/-- Actual sequential paths add the allowance of every stored source-position stage. -/
lemma wordCode_eventCount (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) :
    ∀ (atoms : List (Atom width))
      (path : (wordCode (oracles := oracles) (operations := operations) (services := services)
        layout wide physical sameWires source output atoms).Path),
    ((wordCode layout wide physical sameWires source output atoms).eventTrace path).length ≤
      3 * atoms.length := by
  intro atoms
  induction atoms with
  | nil => intro path; exact le_rfl
  | cons atom rest ih =>
      intro path
      change List.length (_ ++ _) ≤ _
      rw [List.length_append]
      have first := atomCode_eventCount layout wide physical sameWires source output atom path.1
      have later := ih path.2
      simp only [List.length_cons]
      omega

private lemma word_length (width : Nat) : (word width).length ≤ 4 * width := by
  have stepBound (index : Fin (width - 1)) : (stepWord index).length ≤ 4 := by
    unfold stepWord
    split <;> simp
  have sequenceBound (count : Nat) (indices : Fin count → Fin (width - 1)) :
      ((List.ofFn fun index => stepWord (indices index)).flatten).length ≤ 4 * count := by
    induction count with
    | zero => exact le_rfl
    | succ count ih =>
        rw [List.ofFn_succ, List.flatten_cons, List.length_append]
        have first := stepBound (indices 0)
        have later := ih (fun index => indices index.succ)
        omega
  exact (sequenceBound (width - 1) id).trans (Nat.mul_le_mul_left 4 (Nat.sub_le _ _))

/-- The original offset comparisons emit at most one real native CNOT per source bit. -/
lemma offsetCode_eventCount (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (path : (offsetCode (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires source).Path) :
    ((offsetCode layout physical sameWires source).eventTrace path).length ≤ width := by
  simpa only [offsetCode, Nat.mul_one] using Circuit.forRange_eventCount_le width
    (offsetBit (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires source) 1
    (fun index selected => bit_count physical sameWires source index _ _ 1 (by change 1 ≤ 1; omega)
      (by change 0 ≤ 1; omega) selected) path

/-- A width-only allowance bounds every actual path of this complete streaming prefix. -/
lemma code_eventCount (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (path : (code (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires source output).Path) :
    ((code layout wide physical sameWires source output).eventTrace path).length ≤ 13 * width := by
  change List.length (_ ++ _) ≤ _
  rw [List.length_append]
  have first := offsetCode_eventCount layout physical sameWires source path.1
  have later := wordCode_eventCount layout wide physical sameWires source output _ path.2
  have count := word_length width
  omega

/-- Quantum time at unit event durations is bounded on that identical actual path. -/
lemma code_depth (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (path : (code (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires source output).Path) :
    (code layout wide physical sameWires source output).depth (fun _ => 1) path ≤ 13 * width := by
  have counted := Circuit.depth_le_weightedCount_of_pool_le
    (code layout wide physical sameWires source output) (fun _ => 1) _ path le_rfl
  have bounded : (code layout wide physical sameWires source output).depth (fun _ => 1) path ≤
      ((code layout wide physical sameWires source output).eventTrace path).length := by
    simpa [Circuit.resourcePool, ResourcePool.weightedCount_ofList] using counted
  exact bounded.trans (code_eventCount layout wide physical sameWires source output path)

/-- The actual prefix introduces no resident or auxiliary storage beyond its full caller context. -/
lemma code_spaces (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (path : (code (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires source output).Path) :
    (code layout wide physical sameWires source output).peakResidentSpace path = ctx.residentSpace ∧
      (code layout wide physical sameWires source output).peakAuxiliarySpace path =
        ctx.auxiliarySpace :=
  ⟨Circuit.fixed_peakResidentSpace _ _, Circuit.fixed_peakAuxiliarySpace _ _⟩


private lemma placed_size (target : EncodedBit encoding) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : CWriteRef ctx (.finite (ctx.quantumLayout.wire
      (MeasuredUncompute.placedWire target physical ctx sameWires)).dimension)) :
    (MeasuredUncompute.placedCircuit (oracles := oracles) target physical ctx sameWires
      output operations services false).size = 13 := by
  have correctionSize (outcome : Fin (ctx.quantumLayout.wire
      (MeasuredUncompute.placedWire target physical ctx sameWires)).dimension) :
      (MeasuredUncompute.placedCorrection (oracles := oracles) target physical ctx
        sameWires outcome).size = 2 := by
    change 1 + (MeasuredUncompute.correction (oracles := oracles) target physical _).size = 2
    unfold MeasuredUncompute.correction QuditShift.qubitShiftCircuit
    split <;> rfl
  have dimension : ((ctx.quantumLayout.wire
      (MeasuredUncompute.placedWire target physical ctx sameWires)).dimension : Nat) = 2 :=
    congrArg PNat.val (MeasuredUncompute.placedWire_qubit target physical ctx sameWires)
  have hadamardSize : (MeasuredUncompute.placedHadamard (oracles := oracles) target physical
      ctx sameWires).size = 2 := rfl
  unfold MeasuredUncompute.placedCircuit
  simp only [Circuit.size, hadamardSize]
  rw [Circuit.finiteSelectedUnitary, Circuit.switch_size]
  simp only [Circuit.size, correctionSize, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, dimension]


/-- Every stored stage counts both native arms or both physical reset outcomes. -/
lemma atomCode_size (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (atom : Atom width) :
    (atomCode (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires source output atom).size ≤ 15 := by
  cases atom with
  | compute index => exact computeCode_size layout wide physical sameWires source index
  | finish index =>
      exact (finishCode_size layout wide physical sameWires source index).le.trans (by decide)
  | extract index =>
      change 1 + (1 + (GateSpec.programList physical oracles
        (layout.extractCarryGates index)).size) ≤ 15
      rw [GateSpec.gateSpec_programList_size]
      unfold Layout.extractCarryGates
      split <;> simp
  | vent index positive =>
      exact (placed_size (layout.carryHelper index.val) physical sameWires _).le.trans (by decide)

/-- Every chronological stage pays for its syntax and an explicit sequential constructor. -/
lemma wordCode_size (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (atoms : List (Atom width)) :
    (wordCode (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires source output atoms).size ≤ 16 * atoms.length + 1 := by
  induction atoms with
  | nil => exact le_rfl
  | cons atom rest ih =>
      change 1 + (atomCode layout wide physical sameWires source output atom).size +
        (wordCode layout wide physical sameWires source output rest).size ≤ _
      have first := atomCode_size (oracles := oracles) (operations := operations)
        (services := services) layout wide physical sameWires source output atom
      simp only [List.length_cons]
      omega

/-- The complete stored syntax has an independent linear width allowance, before execution. -/
lemma code_size (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) :
    (code (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires source output).size ≤ 74 * width + 3 := by
  change 1 + (offsetCode layout physical sameWires source).size +
    (wordCode layout wide physical sameWires source output (word width)).size ≤ _
  rw [offsetCode_size]
  have stages := wordCode_size (oracles := oracles) (operations := operations)
    (services := services) layout wide physical sameWires source output (word width)
  have count := word_length width
  omega

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Streaming
