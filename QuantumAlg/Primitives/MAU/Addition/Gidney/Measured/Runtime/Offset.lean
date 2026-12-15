/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Bits
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Streaming.Gates
import all QuantumAlg.Core.Execution.Classical.Composition.Range

/-!
# Actual stored-word offset instructions on the original measured-adder ports

Each original target receives the same control CNOT when the corresponding
stored arithmetic bit is one. The word is read through structural bit operands;
its value never constructs a circuit. All width-indexed comparison arms are
stored, including those which are not taken.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime

noncomputable section

open Execution EncodedBit

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

/-- One fixed addressed CNOT is the original offset instruction for this target position. -/
def offsetGate (layout : Layout encoding width) (index : Fin width) : GateSpec encoding :=
  .cnot layout.control (layout.target index) (layout.control_target_ne index)

/-- The original source bit decides whether its stored addressed CNOT executes. -/
def offsetBit (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (index : Fin width) :
    Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false :=
  bitChoice physical sameWires source index [offsetGate layout index] []

/-- All original offset positions execute in increasing little-endian arithmetic order. -/
def offsetCode (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) :
    Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false :=
  Circuit.forRange width (offsetBit layout physical sameWires source)

/-- The selected native lists are exactly the original static offset gate list. -/
lemma offset_selected_gates (layout : Layout encoding width)
    (source : CInputRef ctx (.unsignedWord width)) (store : Store ctx) :
    (List.ofFn fun index : Fin width =>
      if (store.read (bitInput source index)).toBool then [offsetGate layout index]
        else []).flatten =
        layout.offsetGates (storedWord source store) := by
  simp only [bitInput_read]
  rfl

/-- This actual bit instruction retains every classical cell, history and reference coordinate. -/
lemma offsetBit_execute (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (index : Fin width)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (offsetBit layout physical sameWires source index).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (bitOperator physical sameWires source index [offsetGate layout index] []
          environment.quantum entry.1) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
            let result := bitRecord (oracles := oracles) (operations := operations)
              (services := services) physical sameWires source index [offsetGate layout index]
                [] entry.1
            (result.1, (entry.2.1, (entry.2.2, result.2)))) :=
  bitChoice_execute physical sameWires source index [offsetGate layout index] []
    environment Reference state

/-- One comparison stores both complete native arms and their physical placements. -/
lemma offsetBit_size (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (index : Fin width) :
    (offsetBit (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires source index).size = 9 :=
  bitChoice_size physical sameWires source index [offsetGate layout index] []

/-- The complete actual offset stores a linear number of nodes, also for a zero-width word. -/
lemma offsetCode_size (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) :
    (offsetCode (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires source).size = 10 * width + 1 := by
  have rangeSize (count : Nat) (indices : Fin count → Fin width) :
      (Circuit.forRange count fun index =>
        offsetBit (oracles := oracles) (operations := operations) (services := services)
          layout physical sameWires source (indices index)).size = 10 * count + 1 := by
    induction count with
    | zero => rfl
    | succ count induction =>
        change 1 + (offsetBit (oracles := oracles) (operations := operations)
          (services := services) layout physical sameWires source (indices 0)).size +
          (Circuit.forRange count fun index =>
            offsetBit (oracles := oracles) (operations := operations) (services := services)
              layout physical sameWires source (indices index.succ)).size = _
        rw [offsetBit_size, induction]
        omega
  exact rangeSize width id

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime
