/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Bits
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Streaming.Gates

/-!
# Fixed native carry arms reading the actual stored offset

Only one offset bit affects each original carry computation and final carry xor.
The physical target, alternating helpers and omitted low Toffoli are unchanged.
Both native possibilities are stored before execution. No word value constructs
an instruction or introduces an extra quantum control.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime

noncomputable section

open Execution EncodedBit

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

/-- The original next-carry word with its sole data-dependent Boolean exposed. -/
def computeGates (layout : Layout encoding width) (wide : 2 ≤ width)
    (index : Fin (width - 1)) (bit : Bool) : List (GateSpec encoding) :=
  let position : Fin width := ⟨index.val, by omega⟩
  if index.val = 0 then
    if bit then
      [.toffoli (layout.target position) layout.control (layout.nextCarry wide index)
        (layout.control_target_ne position).symm (layout.target_nextCarry_ne wide index)
        (layout.control_nextCarry_ne wide index)]
    else []
  else affineToffoliGates layout.control (layout.target position) (layout.carryHelper index.val)
    (layout.nextCarry wide index) (layout.control_target_ne position) (layout.control_clean_ne _)
    (layout.target_clean_ne position _) (layout.target_nextCarry_ne wide index)
    (layout.carryHelper_nextCarry_ne wide index) false bit

/-- The literal original static carry construction depends on this bit alone. -/
lemma computeGates_original (layout : Layout encoding width) (wide : 2 ≤ width)
    (constant : BitVec width) (index : Fin (width - 1)) :
    layout.computeCarryGates wide constant index =
      computeGates layout wide index (constant.getLsbD index.val) := rfl

/-- The original final carry xor with its sole offset bit exposed. -/
def finishGates (layout : Layout encoding width) (wide : 2 ≤ width)
    (index : Fin (width - 1)) (bit : Bool) : List (GateSpec encoding) :=
  if bit then
    [.cnot layout.control (layout.nextCarry wide index) (layout.control_nextCarry_ne wide index)]
  else []

/-- Finishing the original carry also depends on the same single offset bit. -/
lemma finishGates_original (layout : Layout encoding width) (wide : 2 ≤ width)
    (constant : BitVec width) (index : Fin (width - 1)) :
    layout.finishCarryGates wide constant index =
      finishGates layout wide index (constant.getLsbD index.val) := rfl

/-- The existing word supplies the same valid arithmetic position at full width. -/
def carryPosition (index : Fin (width - 1)) : Fin width := ⟨index.val, by omega⟩

/-- Both original native next-carry possibilities are stored in this actual comparison. -/
def computeCode (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (index : Fin (width - 1)) :
    Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false :=
  bitChoice physical sameWires source (carryPosition index)
    (computeGates layout wide index true) (computeGates layout wide index false)

/-- The original finishing CNOT and its literal empty alternative are both stored. -/
def finishCode (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (index : Fin (width - 1)) :
    Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false :=
  bitChoice physical sameWires source (carryPosition index)
    (finishGates layout wide index true) (finishGates layout wide index false)

private lemma selected_compute (layout : Layout encoding width) (wide : 2 ≤ width)
    (constant : BitVec width) (index : Fin (width - 1)) :
    (if constant.getLsbD index.val then computeGates layout wide index true
      else computeGates layout wide index false) =
        layout.computeCarryGates wide constant index := by
  rw [computeGates_original]
  cases constant.getLsbD index.val <;> rfl

private lemma selected_finish (layout : Layout encoding width) (wide : 2 ≤ width)
    (constant : BitVec width) (index : Fin (width - 1)) :
    (if constant.getLsbD index.val then finishGates layout wide index true
      else finishGates layout wide index false) = layout.finishCarryGates wide constant index := by
  rw [finishGates_original]
  cases constant.getLsbD index.val <;> rfl

/-- Computing the real carry has exactly the original full-frame native operator and record. -/
lemma computeCode_execute (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (index : Fin (width - 1))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (computeCode layout wide physical sameWires source index).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((native physical sameWires
          (layout.computeCarryGates wide (storedWord source entry.1) index)).matrix
            environment.quantum) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
              let result := bitRecord (oracles := oracles) (operations := operations)
                (services := services) physical sameWires source (carryPosition index)
                  (computeGates layout wide index true) (computeGates layout wide index false)
                  entry.1
              (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  have actual := bitChoice_execute physical sameWires source (carryPosition index)
    (computeGates layout wide index true) (computeGates layout wide index false)
    environment Reference state
  have chosen (store : Store ctx) :
      bitOperator physical sameWires source (carryPosition index)
          (computeGates layout wide index true) (computeGates layout wide index false)
          environment.quantum store =
        (native physical sameWires
          (layout.computeCarryGates wide (storedWord source store) index)).matrix
            environment.quantum := by
    exact congrArg (fun gates : List (GateSpec encoding) =>
      (native physical sameWires gates).matrix environment.quantum)
      (selected_compute layout wide (storedWord source store) index)
  simp only [chosen] at actual
  refine actual.trans ?_
  exact ExecutionState.executionState_mapClassical_congr_decision
    _ _ _ (fun _ => rfl) _ _

/-- Finishing the real carry retains its exact native operator and complete classical record. -/
lemma finishCode_execute (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (index : Fin (width - 1))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (finishCode layout wide physical sameWires source index).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((native physical sameWires
          (layout.finishCarryGates wide (storedWord source entry.1) index)).matrix
            environment.quantum) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
              let result := bitRecord (oracles := oracles) (operations := operations)
                (services := services) physical sameWires source (carryPosition index)
                  (finishGates layout wide index true) (finishGates layout wide index false)
                  entry.1
              (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  have actual := bitChoice_execute physical sameWires source (carryPosition index)
    (finishGates layout wide index true) (finishGates layout wide index false)
    environment Reference state
  have chosen (store : Store ctx) :
      bitOperator physical sameWires source (carryPosition index)
          (finishGates layout wide index true) (finishGates layout wide index false)
          environment.quantum store =
        (native physical sameWires
          (layout.finishCarryGates wide (storedWord source store) index)).matrix
            environment.quantum := by
    exact congrArg (fun gates : List (GateSpec encoding) =>
      (native physical sameWires gates).matrix environment.quantum)
      (selected_finish layout wide (storedWord source store) index)
  simp only [chosen] at actual
  refine actual.trans ?_
  exact ExecutionState.executionState_mapClassical_congr_decision
    _ _ _ (fun _ => rfl) _ _

/-- Both complete carry arms have a uniform fixed syntax bound, including the omitted low gate. -/
lemma computeCode_size (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (index : Fin (width - 1)) :
    (computeCode (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires source index).size ≤ 15 := by
  unfold computeCode
  rw [bitChoice_size]
  by_cases low : index.val = 0
  · have first : (computeGates layout wide index true).length = 1 := by
      rw [computeGates, ite_eq_left low]
      rfl
    have second : (computeGates layout wide index false).length = 0 := by
      rw [computeGates, ite_eq_left low]
      rfl
    rw [first, second]
    decide
  · have first : (computeGates layout wide index true).length = 3 := by
      rw [computeGates, ite_eq_right low]
      rfl
    have second : (computeGates layout wide index false).length = 1 := by
      rw [computeGates, ite_eq_right low]
      rfl
    rw [first, second]

/-- The finishing comparison stores its CNOT and empty arm in exactly nine nodes. -/
lemma finishCode_size (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (index : Fin (width - 1)) :
    (finishCode (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires source index).size = 9 :=
  bitChoice_size physical sameWires source (carryPosition index)
    (finishGates layout wide index true) (finishGates layout wide index false)

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime
