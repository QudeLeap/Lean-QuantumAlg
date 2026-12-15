/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Comparison.Complete
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Comparison.Resources

/-!
# Paid comparison with one complete state and resource record

The actual three preparation writes produce the stored zero test and negative
threshold consumed by the unchanged comparison. Their chronological paths,
overwritten Store fibers and paid events precede the same native record that
witnesses the full joint quantum action and its exact dependency evaluation.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Comparison

noncomputable section

open Execution ClassicalRoutines.CounterDispatch

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}

/-- Literal labels of the three paid original-width instructions, in their executed order. -/
def preparationEvents (width : Nat) :
    List (Resource.Event (.quantum AlgorithmGate.model oracles BitWord.model services)) :=
  [.classicalOperation (BitWord.selectedCoordinate (.wordBinary .sub width)),
   .classicalOperation (BitWord.selectedCoordinate (.wordBinary .equal width)),
   .classicalOperation (BitWord.selectedCoordinate (.wordBinary .sub width))]

/-- The real preparation path emits the three literal classical events. -/
lemma prepare_events_literal (threshold : CInputRef ctx (.unsignedWord width))
    (negative : CWriteRef ctx (.unsignedWord width)) (isZero : CWriteRef ctx .bit)
    (path : (prepare (oracles := oracles) (services := services)
      threshold negative isZero).Path) :
    (prepare threshold negative isZero).eventTrace path =
      preparationEvents (oracles := oracles) (services := services) width :=
  prepare_events threshold negative isZero path

/-- The same native leaf has one paid duration at either allocation index. -/
private lemma native_leaf_depth {model : ExecutionModel} [BitWord.Selected model]
    {inner : RuntimeCtx model.kind} {input output : CShape} {allowAllocation : Bool}
    (op : ClassicalOp input output inner inner) (duration : Resource.Event model → Nat)
    (path : (Native.leaf (model := model) (allowAllocation := allowAllocation) op).Path) :
    (Native.leaf (model := model) (allowAllocation := allowAllocation) op).depth duration path =
      duration (.classicalOperation
        (BitWord.selectedCoordinate (execution := model) op.label)) := by
  change (BitWord.instruction (execution := model) op).Path at path
  change (BitWord.instruction (execution := model) op).depth duration path = _
  exact BitWord.bitWord_instruction_depth op duration path

/-- Arbitrary durations charge all three actual classical instructions before the native body. -/
lemma prepare_depth_literal (threshold : CInputRef ctx (.unsignedWord width))
    (negative : CWriteRef ctx (.unsignedWord width)) (isZero : CWriteRef ctx .bit)
    (duration : Resource.Event
      (.quantum AlgorithmGate.model oracles BitWord.model services) → Nat)
    (path : (prepare (oracles := oracles) (services := services)
      threshold negative isZero).Path) :
    DepthExpr.depthEval duration ((prepare threshold negative isZero).eventDepth path) =
      duration (.classicalOperation (BitWord.selectedCoordinate (.wordBinary .sub width))) +
        (duration (.classicalOperation (BitWord.selectedCoordinate (.wordBinary .equal width))) +
          duration (.classicalOperation (BitWord.selectedCoordinate (.wordBinary .sub width)))) :=
    by
  have first := native_leaf_depth
    (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    (allowAllocation := false) (clearOp threshold negative) duration path.1
  have second := native_leaf_depth
    (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    (allowAllocation := false) (zeroOp threshold negative isZero) duration path.2.1
  have third := native_leaf_depth
    (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    (allowAllocation := false) (negateOp threshold negative) duration path.2.2
  exact congrArg₂ Nat.add first (congrArg₂ Nat.add second third)

/-- The actual preparation record selects the same complete comparison word. -/
private lemma preparedRecord_selectedWord (layout : Reduction.Layout encoding width)
    (wide : 2 ≤ width) (threshold : CInputRef ctx (.unsignedWord width))
    (negative : CWriteRef ctx (.unsignedWord width)) (isZero : CWriteRef ctx .bit)
    (sourceWord : negative.key ∉ threshold.storageKeys)
    (sourceFlag : isZero.key ∉ threshold.storageKeys)
    (separate : negative.key ≠ isZero.key) (store : Store ctx) :
    (if ((prepareRecord (oracles := oracles) (services := services)
        threshold negative isZero store).1.read (.storage isZero.toCStorageRef)).toBool then []
      else activeWord layout wide (storedWord (preparedRead negative)
        (prepareRecord (oracles := oracles) (services := services)
          threshold negative isZero store).1)) =
      layout.comparisonGates wide (storedWord threshold store) :=
  (congrArg (fun prepared : Store ctx =>
    if (prepared.read (.storage isZero.toCStorageRef)).toBool then []
    else activeWord layout wide (storedWord (preparedRead negative) prepared))
      (prepareRecord_store (oracles := oracles) (services := services)
        threshold negative isZero store)).trans
    (complete_selectedWord layout wide threshold negative isZero
      sourceWord sourceFlag separate store)

/-- One actual comparison record carries full execution, paid events and unchanged native depth.
-/
lemma complete_record_resources (layout : Reduction.Layout encoding width) (wide : 2 ≤ width)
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
      (∀ (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
        services).Environment) (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (services.HiddenState × History)),
        (complete (oracles := oracles) (services := services)
          layout wide physical sameWires threshold negative isZero).execute
            environment Reference state =
          (state.applyUnitary fun entry => UnitaryOperator.prodTensor
            ((native physical sameWires
              (layout.comparisonGates wide (storedWord threshold entry.1))).matrix
                environment.quantum) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
                  let before := prepareRecord (oracles := oracles) (services := services)
                    threshold negative isZero entry.1
                  (before.1, (entry.2.1, (entry.2.2,
                    (before.2, comparisonRecord before.1)))))) ∧
      (∀ store,
        let before := prepareRecord (oracles := oracles) (services := services)
          threshold negative isZero store
        (complete (oracles := oracles) (services := services)
          layout wide physical sameWires threshold negative isZero).eventTrace
            (before.2, comparisonRecord before.1) =
          preparationEvents (oracles := oracles) (services := services) width ++
            (native physical sameWires
              (layout.comparisonGates wide (storedWord threshold store))).eventTrace
                BitWord.model services) ∧
      (∀ (duration : Resource.Event
          (.quantum AlgorithmGate.model oracles BitWord.model services) → Nat) store,
        let before := prepareRecord (oracles := oracles) (services := services)
          threshold negative isZero store
        DepthExpr.depthEval duration
            ((complete (oracles := oracles) (services := services)
              layout wide physical sameWires threshold negative isZero).eventDepth
              (before.2, comparisonRecord before.1)) =
          duration (.classicalOperation (BitWord.selectedCoordinate (.wordBinary .sub width))) +
            (duration (.classicalOperation
              (BitWord.selectedCoordinate (.wordBinary .equal width))) +
              duration (.classicalOperation
                (BitWord.selectedCoordinate (.wordBinary .sub width)))) +
            DepthExpr.depthEval duration ((native physical sameWires
              (layout.comparisonGates wide (storedWord threshold store))).eventDepth
                BitWord.model services)) := by
  obtain ⟨comparisonRecord, actual⟩ := code_record_resources (oracles := oracles)
    (operations := BitWord.model) (services := services) layout wide physical sameWires
      (preparedRead negative) (.storage isZero.toCStorageRef)
  refine ⟨comparisonRecord, ?_, ?_, ?_⟩
  · intro environment reference history _ initial
    refine (Circuit.execute_seq (environment := environment) (Reference := reference)
      (prepare (oracles := oracles) (services := services) threshold negative isZero)
      (code (oracles := oracles) (operations := BitWord.model) (services := services)
        layout wide physical sameWires (preparedRead negative) (.storage isZero.toCStorageRef))
      initial).trans ?_
    rw [prepare_execute, actual.execution environment]
    simp only [ExecutionState.applyUnitary_mapClassical, State.mapHistory,
      ExecutionState.executionState_mapClassical_comp, Function.comp_def,
      prepareRecord_store,
      complete_selectedWord layout wide threshold negative isZero sourceWord sourceFlag separate]
    exact ExecutionState.executionState_mapClassical_congr _ rfl
  · intro store
    have first := prepare_events_literal (oracles := oracles) (services := services)
      threshold negative isZero
      (prepareRecord (oracles := oracles) (services := services) threshold negative isZero store).2
    have second := actual.events
      (prepareRecord (oracles := oracles) (services := services) threshold negative isZero store).1
    have word := preparedRecord_selectedWord (oracles := oracles) (services := services)
      layout wide threshold negative isZero sourceWord sourceFlag separate store
    exact congrArg₂ List.append first (second.trans (congrArg
      (fun gates : List (EncodedBit.GateSpec encoding) =>
        (native physical sameWires gates).eventTrace BitWord.model services) word))
  · intro duration store
    have first := prepare_depth_literal (oracles := oracles) (services := services)
      threshold negative isZero duration
      (prepareRecord (oracles := oracles) (services := services) threshold negative isZero store).2
    have second := actual.depth duration
      (prepareRecord (oracles := oracles) (services := services) threshold negative isZero store).1
    have word := preparedRecord_selectedWord (oracles := oracles) (services := services)
      layout wide threshold negative isZero sourceWord sourceFlag separate store
    exact congrArg₂ Nat.add first (second.trans (congrArg
      (fun gates : List (EncodedBit.GateSpec encoding) =>
        DepthExpr.depthEval duration
          ((native physical sameWires gates).eventDepth BitWord.model services)) word))

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Comparison
