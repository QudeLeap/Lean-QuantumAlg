/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Tail.Agreement
import all QuantumAlg.Core.Execution.Circuit.Allocation
import all QuantumAlg.Core.Execution.Circuit.Switch.Size

/-!
# Independent same-path tail resources and complete stored syntax

The comparison below follows the actual phase reads and actual carry record.
It preserves the original event order and arbitrary-duration depth, rather
than deriving costs from operator equality. Static size counts both stored
phase outcomes, both arithmetic-bit arms, placements, and sequences. The
caller context already includes all original source and record cells.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Tail

noncomputable section

open Execution EncodedBit
open scoped BigOperators

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

private lemma phase_append_trace (layout : Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (store : Store ctx)
    (suffix : List (Instruction encoding (width - 2)))
    (outcomes : Instruction.WordOutcomes physical sameWires suffix) :
    ∀ (count : Nat) (indices : Fin count → Fin (width - 2)),
      (Instruction.wordCircuit (oracles := oracles) (operations := operations)
        (services := services) physical sameWires output
          (phaseInstructions layout count indices ++ suffix)).eventTrace
        (Instruction.wordActualRecord physical sameWires output
          (phaseInstructions layout count indices ++ suffix) store
          (Instruction.appendOutcomes physical sameWires
            (phaseInstructions layout count indices) suffix
            (phaseOutcomes layout physical sameWires count indices) outcomes)).2 =
      (Circuit.forRange count fun index => phaseBit layout physical sameWires output
        (indices index)).eventTrace
          (phaseRangeRecord layout physical sameWires output count indices store) ++
        (Instruction.wordCircuit physical sameWires output suffix).eventTrace
          (Instruction.wordActualRecord physical sameWires output suffix store outcomes).2 := by
  intro count
  induction count with
  | zero => intro indices; rfl
  | succ count ih =>
      intro indices
      simp only [phaseInstructions, List.cons_append, Instruction.wordCircuit,
        Instruction.appendOutcomes, phaseOutcomes, Instruction.wordActualRecord,
        Instruction.actualRecord, Circuit.forRange, Circuit.eventTrace, phaseRangeRecord]
      rw [ih, List.append_assoc]
      rfl

private lemma phase_append_depth (layout : Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (store : Store ctx)
    (duration : Resource.Event (.quantum AlgorithmGate.model oracles operations services) → Nat)
    (suffix : List (Instruction encoding (width - 2)))
    (outcomes : Instruction.WordOutcomes physical sameWires suffix) :
    ∀ (count : Nat) (indices : Fin count → Fin (width - 2)),
      (Instruction.wordCircuit (oracles := oracles) (operations := operations)
        (services := services) physical sameWires output
          (phaseInstructions layout count indices ++ suffix)).depth duration
        (Instruction.wordActualRecord physical sameWires output
          (phaseInstructions layout count indices ++ suffix) store
          (Instruction.appendOutcomes physical sameWires
            (phaseInstructions layout count indices) suffix
            (phaseOutcomes layout physical sameWires count indices) outcomes)).2 =
      (Circuit.forRange count fun index => phaseBit layout physical sameWires output
        (indices index)).depth duration
          (phaseRangeRecord layout physical sameWires output count indices store) +
        (Instruction.wordCircuit physical sameWires output suffix).depth duration
          (Instruction.wordActualRecord physical sameWires output suffix store outcomes).2 := by
  intro count
  induction count with
  | zero => intro indices; exact (Nat.zero_add _).symm
  | succ count ih =>
      intro indices
      let head := (phaseBit (oracles := oracles) (operations := operations) (services := services)
        layout physical sameWires output (indices 0)).depth duration
          (phaseBitRecord layout physical sameWires output (indices 0) store)
      have later := ih (fun index => indices index.succ)
      have lifted := congrArg (fun time => head + time) later
      exact lifted.trans (Nat.add_assoc _ _ _).symm

/-- The identical actual tail path has the original full chronological native-event trace. -/
lemma code_events_agree (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (store : Store ctx) :
    (code (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires source output).eventTrace
        (record layout physical sameWires source output store) =
      (Instruction.wordCircuit physical sameWires output
        (originalWord layout (storedWord source store))).eventTrace
          (Instruction.wordActualRecord physical sameWires output
            (originalWord layout (storedWord source store)) store
            (originalOutcomes layout physical sameWires (storedWord source store))).2 := by
  let phases := phaseInstructions layout (width - 2) id
  let measured := phaseOutcomes layout physical sameWires (width - 2) id
  let last : List (Instruction encoding (width - 2)) := [.native layout.complementGates]
  let remaining : List (Instruction encoding (width - 2)) :=
    .native (layout.carryLayout.gates ((storedWord source store).setWidth (width - 2))) ::
      (phases ++ last)
  let complement := (native (oracles := oracles) physical sameWires
    layout.complementGates).eventTrace operations services
  let phase := (phaseCode (oracles := oracles) (operations := operations) (services := services)
    layout physical sameWires output).eventTrace
      (phaseRangeRecord layout physical sameWires output (width - 2) id store)
  let carryNative := (native (oracles := oracles) physical sameWires
    (layout.carryLayout.gates ((storedWord source store).setWidth (width - 2)))).eventTrace
      operations services
  have finish := phase_append_trace (oracles := oracles) (operations := operations)
    (services := services) layout physical sameWires output store last ((), ()) (width - 2) id
  have first := phase_append_trace (oracles := oracles) (operations := operations)
    (services := services) layout physical sameWires output store remaining
      ((), Instruction.appendOutcomes physical sameWires phases last measured ((), ()))
      (width - 2) id
  have old := (congrArg (fun traces => complement ++ traces) first).trans
    (congrArg (fun traces => complement ++ (phase ++ (carryNative ++ traces))) finish)
  have carry := (carryRecord_actual (oracles := oracles) (operations := operations)
    (services := services) layout physical sameWires source).events store
  change complement ++ (phase ++ ((Carry.code false false physical sameWires source
    layout.carryLayout (Nat.sub_le width 2)).eventTrace
      (carryRecord layout physical sameWires source store) ++ (phase ++ complement))) = _
  rw [carry]
  symm
  refine old.trans ?_
  simp only [last, Instruction.wordCircuit, Instruction.wordActualRecord,
    Instruction.actualRecord, Circuit.eventTrace, List.append_nil]
  rfl

/-- Arbitrary event durations preserve the original depth on that same complete actual record. -/
lemma code_depth_agree (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (store : Store ctx)
    (duration : Resource.Event (.quantum AlgorithmGate.model oracles operations services) → Nat) :
    (code layout physical sameWires source output).depth duration
        (record layout physical sameWires source output store) =
      (Instruction.wordCircuit physical sameWires output
        (originalWord layout (storedWord source store))).depth duration
          (Instruction.wordActualRecord physical sameWires output
            (originalWord layout (storedWord source store)) store
            (originalOutcomes layout physical sameWires (storedWord source store))).2 := by
  let phases := phaseInstructions layout (width - 2) id
  let measured := phaseOutcomes layout physical sameWires (width - 2) id
  let last : List (Instruction encoding (width - 2)) := [.native layout.complementGates]
  let remaining : List (Instruction encoding (width - 2)) :=
    .native (layout.carryLayout.gates ((storedWord source store).setWidth (width - 2))) ::
      (phases ++ last)
  let complement := DepthExpr.depthEval duration
    ((native (oracles := oracles) physical sameWires layout.complementGates).eventDepth
      operations services)
  let phase := (phaseCode (oracles := oracles) (operations := operations) (services := services)
    layout physical sameWires output).depth duration
      (phaseRangeRecord layout physical sameWires output (width - 2) id store)
  let carryNative := DepthExpr.depthEval duration ((native (oracles := oracles)
    physical sameWires
    (layout.carryLayout.gates ((storedWord source store).setWidth (width - 2)))).eventDepth
      operations services)
  have finish := phase_append_depth (oracles := oracles) (operations := operations)
    (services := services) layout physical sameWires output store duration last ((), ())
      (width - 2) id
  have first := phase_append_depth (oracles := oracles) (operations := operations)
    (services := services) layout physical sameWires output store duration remaining
      ((), Instruction.appendOutcomes physical sameWires phases last measured ((), ()))
      (width - 2) id
  have old := (congrArg (fun time => complement + time) first).trans
    (congrArg (fun time => complement + (phase + (carryNative + time))) finish)
  have carry := (carryRecord_actual (oracles := oracles) (operations := operations)
    (services := services) layout physical sameWires source).depth duration store
  change complement + (phase + (DepthExpr.depthEval duration
    ((Carry.code false false physical sameWires source layout.carryLayout
      (Nat.sub_le width 2)).eventDepth (carryRecord layout physical sameWires source store)) +
        (phase + complement))) = _
  rw [carry]
  symm
  refine old.trans ?_
  simp only [last, Instruction.wordCircuit, Instruction.wordActualRecord,
    Instruction.actualRecord, Circuit.depth, Circuit.eventDepth, DepthExpr.depthEval, Nat.add_zero]
  rfl

/-- Both finite phase arms and their physical placement are counted before execution. -/
lemma phaseBit_size (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (index : Fin (width - 2)) :
    (phaseBit (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires output index).size = 7 := by
  let input : CInputRef ctx (.finite 2) := .storage (output index).toCStorageRef
  let arms (value : Fin (↑(2 : ℕ+))) :
      Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false :=
    .unitary (Instruction.placedPhaseProgram physical sameWires (layout.dirty index) value)
  have armSize (value : Fin 2) : (arms value).size = 3 := by
    change 1 + (1 + (Instruction.phaseProgram (oracles := oracles) physical
      (layout.dirty index) value).size) = 3
    unfold Instruction.phaseProgram
    split <;> rfl
  calc
    _ = ((2 : ℕ+) : Nat) - 1 + ∑ value, (arms value).size :=
      Circuit.switch_size (dimension := 2) input arms
    _ = ((2 : ℕ+) : Nat) - 1 + ∑ _value : Fin (↑(2 : ℕ+)), 3 :=
      congrArg (fun sum : Nat => ((2 : ℕ+) : Nat) - 1 + sum)
        (Finset.sum_congr rfl fun value _ => armSize value)
    _ = 7 := by decide

/-- Every phase loop stores its full body at every structural arithmetic position. -/
lemma phaseCode_size (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) :
    (phaseCode (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires output).size = 8 * (width - 2) + 1 := by
  have countSize (count : Nat) (indices : Fin count → Fin (width - 2)) :
      (Circuit.forRange count fun index => phaseBit (oracles := oracles)
        (operations := operations) (services := services)
          layout physical sameWires output (indices index)).size = 8 * count + 1 := by
    induction count with
    | zero => rfl
    | succ count ih =>
        change 1 + (phaseBit layout physical sameWires output (indices 0)).size +
          (Circuit.forRange count fun index => phaseBit layout physical sameWires output
            (indices index.succ)).size = _
        rw [phaseBit_size, ih]
        omega
  exact countSize (width - 2) id

/-- The complete stored tail has a conservative independent linear syntax allowance. -/
lemma code_size (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) :
    (code (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires source output).size ≤ 66 * width + 13 := by
  have complementSize : (Circuit.unitary (operations := operations)
        (classicalOracles := services) (allowAllocation := false)
      (native (oracles := oracles) physical sameWires layout.complementGates)).size =
        2 * width + 3 := by
    change 1 + (1 + (GateSpec.programList physical oracles layout.complementGates).size) = _
    rw [GateSpec.gateSpec_programList_size]
    simp only [Layout.complementGates, List.length_ofFn]
    omega
  have carry := Carry.code_size (oracles := oracles) (operations := operations)
    (services := services) false false physical sameWires source layout.carryLayout
      (Nat.sub_le width 2)
  change 1 + _ + (1 + _ + (1 + _ + (1 + _ + _))) ≤ _
  simp only [complementSize, phaseCode_size]
  omega

/-- The exact full caller context already pays for every source and retained record cell. -/
lemma code_spaces (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (path : (code (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires source output).Path) :
    (code layout physical sameWires source output).peakResidentSpace path = ctx.residentSpace ∧
      (code layout physical sameWires source output).peakAuxiliarySpace path = ctx.auxiliarySpace :=
  ⟨Circuit.fixed_peakResidentSpace _ _, Circuit.fixed_peakAuxiliarySpace _ _⟩

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Tail
