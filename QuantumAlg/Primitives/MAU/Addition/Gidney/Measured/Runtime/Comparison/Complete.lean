/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Comparison.Readout

/-!
# Complete paid runtime comparison on its actual returned Store

The three native preparation writes precede the fixed comparison. Their real
zero flag and negative threshold identify the full quantum operator with the
original comparison at the initial stored threshold. Every overwritten Store
fiber and the two complete chronological paths remain in the final state.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Comparison

noncomputable section

open Execution EncodedBit

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}

/-- Execute the actual paid threshold preparation before the fixed native comparison arms. -/
def complete (layout : Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (threshold : CInputRef ctx (.unsignedWord width))
    (negative : CWriteRef ctx (.unsignedWord width)) (isZero : CWriteRef ctx .bit) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx false :=
  (prepare threshold negative isZero).seq
    (code layout wide physical sameWires (preparedRead negative) (.storage isZero.toCStorageRef))

/-- The actual preparation supplies both conditions used to identify the original comparison word.
-/
lemma complete_selectedWord (layout : Reduction.Layout encoding width) (wide : 2 ≤ width)
    (threshold : CInputRef ctx (.unsignedWord width))
    (negative : CWriteRef ctx (.unsignedWord width)) (isZero : CWriteRef ctx .bit)
    (sourceWord : negative.key ∉ threshold.storageKeys)
    (sourceFlag : isZero.key ∉ threshold.storageKeys)
    (separate : negative.key ≠ isZero.key) (store : Store ctx) :
    (if ((preparedStore threshold negative isZero store).read
        (.storage isZero.toCStorageRef)).toBool then []
      else activeWord layout wide
        (storedWord (preparedRead negative) (preparedStore threshold negative isZero store))) =
      layout.comparisonGates wide (storedWord threshold store) :=
  preparedWord_eq layout wide (preparedRead negative) (.storage isZero.toCStorageRef)
    (preparedStore threshold negative isZero store) (storedWord threshold store)
    (preparedStore_negative threshold negative isZero sourceWord sourceFlag separate store)
    (preparedStore_flag threshold negative isZero sourceWord separate store)

/-- Paid writes and the real selected native path preserve the complete original joint state. -/
lemma complete_execute (layout : Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (threshold : CInputRef ctx (.unsignedWord width))
    (negative : CWriteRef ctx (.unsignedWord width)) (isZero : CWriteRef ctx .bit)
    (sourceWord : negative.key ∉ threshold.storageKeys)
    (sourceFlag : isZero.key ∉ threshold.storageKeys)
    (separate : negative.key ≠ isZero.key) :
    ∃ comparisonRecord : Store ctx →
        (code (oracles := oracles) (operations := BitWord.model) (services := services)
          layout wide physical sameWires (preparedRead negative)
            (.storage isZero.toCStorageRef)).Path,
      ∀ (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
        services).Environment) (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (services.HiddenState × History)),
        (complete layout wide physical sameWires threshold negative isZero).execute
            environment Reference state =
          (state.applyUnitary fun entry => UnitaryOperator.prodTensor
            ((native physical sameWires
              (layout.comparisonGates wide (storedWord threshold entry.1))).matrix
                environment.quantum) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
                  let before := prepareRecord (oracles := oracles) (services := services)
                    threshold negative isZero entry.1
                  (before.1, (entry.2.1, (entry.2.2,
                    (before.2, comparisonRecord before.1))))) := by
  obtain ⟨comparisonRecord, actual⟩ := code_record (oracles := oracles)
    (operations := BitWord.model) (services := services) layout wide physical sameWires
      (preparedRead negative) (.storage isZero.toCStorageRef)
  refine ⟨comparisonRecord, ?_⟩
  intro environment reference history _ initial
  refine (Circuit.execute_seq (environment := environment) (Reference := reference)
    (prepare (oracles := oracles) (services := services) threshold negative isZero)
    (code (oracles := oracles) (operations := BitWord.model) (services := services)
      layout wide physical sameWires (preparedRead negative) (.storage isZero.toCStorageRef))
    initial).trans ?_
  rw [prepare_execute, actual environment]
  simp only [ExecutionState.applyUnitary_mapClassical, State.mapHistory,
    ExecutionState.executionState_mapClassical_comp, Function.comp_def,
    prepareRecord_store,
    complete_selectedWord layout wide threshold negative isZero sourceWord sourceFlag separate]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- The three preparation leaves and both whole comparison arms are included in the literal bound.
-/
lemma complete_size (layout : Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (threshold : CInputRef ctx (.unsignedWord width))
    (negative : CWriteRef ctx (.unsignedWord width)) (isZero : CWriteRef ctx .bit) :
    (complete (oracles := oracles) (services := services)
      layout wide physical sameWires threshold negative isZero).size ≤
        46 * width + 46 * (width - 1) + 29 := by
  have compared := code_size (oracles := oracles) (operations := BitWord.model)
    (services := services) layout wide physical sameWires
      (preparedRead negative) (.storage isZero.toCStorageRef)
  change 1 + (prepare (oracles := oracles) (services := services)
    threshold negative isZero).size + _ ≤ _
  rw [prepare_size]
  omega

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Comparison
