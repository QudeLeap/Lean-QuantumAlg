/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Agreement
import all QuantumAlg.Core.Base.Accounting.ClassicalWeight
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Syntax.Resources

/-!
# Actual syntax and paid preparation of a runtime modular row

The literal syntax includes both zero-test arms, both full measured adders,
both complete comparisons, every placement, and every real classical write.
The supplied caller context pays for all scratch and retained record cells.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction

noncomputable section

open Execution EncodedBit ClassicalRoutines.CounterDispatch

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}

/-- The actual initial test pays subtraction and equality in this exact chronological order. -/
lemma test_events (modulus offset : CInputRef ctx (.unsignedWord width))
    (scratch : Scratch ctx width)
    (path : (test (oracles := oracles) (services := services) modulus offset scratch).Path) :
    (test modulus offset scratch).eventTrace path =
      [.classicalOperation (BitWord.selectedCoordinate (.wordBinary .sub width)),
       .classicalOperation (BitWord.selectedCoordinate (.wordBinary .equal width))] := by
  change (Native.leaf (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      (allowAllocation := false) (Comparison.clearOp modulus scratch.negative)).eventTrace path.1 ++
    (Native.leaf (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      (allowAllocation := false)
      (Comparison.zeroOp offset scratch.negative scratch.isZero)).eventTrace path.2 = _
  rw [Native.leaf_eventTrace, Native.leaf_eventTrace]
  rfl

/-- Arbitrary durations pay both actual initial classical instructions. -/
lemma test_depth (modulus offset : CInputRef ctx (.unsignedWord width))
    (scratch : Scratch ctx width)
    (duration : Resource.Event (.quantum AlgorithmGate.model oracles BitWord.model services) → Nat)
    (path : (test (oracles := oracles) (services := services) modulus offset scratch).Path) :
    (test modulus offset scratch).depth duration path =
      duration (.classicalOperation (BitWord.selectedCoordinate (.wordBinary .sub width))) +
        duration (.classicalOperation (BitWord.selectedCoordinate (.wordBinary .equal width))) :=
  congrArg₂ Nat.add
    (Comparison.native_leaf_depth (model := .quantum AlgorithmGate.model oracles BitWord.model
      services) (allowAllocation := false) (Comparison.clearOp modulus scratch.negative)
      duration path.1)
    (Comparison.native_leaf_depth (model := .quantum AlgorithmGate.model oracles BitWord.model
      services) (allowAllocation := false)
      (Comparison.zeroOp offset scratch.negative scratch.isZero) duration path.2)

/-- All five stored bodies, their sequence nodes and both comparison arms are counted. -/
lemma body_size (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) :
    (body (oracles := oracles) (services := services)
      layout wide physical sameWires offset scratch output).size ≤
        372 * width + 92 * (width - 1) + 101 := by
  have first := Comparison.complete_size (oracles := oracles) (services := services)
    layout wide physical sameWires scratch.thresholdRead scratch.negative scratch.isZero
  have last := Comparison.complete_size (oracles := oracles) (services := services)
    layout wide physical sameWires offset scratch.negative scratch.isZero
  have addFirst := Adder.wideCode_size (oracles := oracles) (operations := BitWord.model)
    (services := services) layout.adderLayout wide physical sameWires offset output
  have addSecond := Adder.wideCode_size (oracles := oracles) (operations := BitWord.model)
    (services := services) layout.adderLayout wide physical sameWires scratch.negativeRead output
  have toggle : (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
      (allowAllocation := false)
      (native (oracles := oracles) physical sameWires layout.toggleFlagGates)).size = 5 := rfl
  change 1 + _ + (1 + _ + (1 + _ + (1 + _ + _))) ≤ _
  rw [toggle]
  omega

/-- The actual test, subtraction, and both whole runtime branches contribute to the code bound. -/
lemma code_size (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) :
    (code (oracles := oracles) (services := services)
      layout wide physical sameWires modulus offset scratch output).size ≤
        372 * width + 92 * (width - 1) + 109 := by
  have actual := body_size (oracles := oracles) (services := services)
    layout wide physical sameWires offset scratch output
  change 1 + 3 + (1 + 1 + (1 + 1 +
    (body (oracles := oracles) (services := services)
      layout wide physical sameWires offset scratch output).size)) ≤ _
  omega

/-- The exact caller storage includes all live input words, scratch and both reused record paths. -/
lemma code_spaces (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (path : (code (oracles := oracles) (services := services)
      layout wide physical sameWires modulus offset scratch output).Path) :
    (code layout wide physical sameWires modulus offset scratch output).peakResidentSpace path =
        ctx.residentSpace ∧
      (code layout wide physical sameWires modulus offset scratch output).peakAuxiliarySpace path =
        ctx.auxiliarySpace :=
  ⟨Circuit.fixed_peakResidentSpace _ _, Circuit.fixed_peakAuxiliarySpace _ _⟩

/-- The identical comparison record emits its three paid operations before its actual native word.
-/
lemma comparison_resources (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (store : Store ctx) :
    let program := Comparison.complete (oracles := oracles) (services := services)
      layout wide physical sameWires source scratch.negative scratch.isZero
    let actual := comparisonRecord (oracles := oracles) (services := services)
      layout wide physical sameWires source scratch store
    let selected := native (oracles := oracles) physical sameWires
      (comparisonWord (oracles := oracles) (services := services) layout wide source scratch store)
    program.eventTrace actual.2 =
        Comparison.preparationEvents (oracles := oracles) (services := services) width ++
          selected.eventTrace BitWord.model services ∧
      ∀ duration, program.depth duration actual.2 =
        duration (.classicalOperation (BitWord.selectedCoordinate (.wordBinary .sub width))) +
          (duration (.classicalOperation (BitWord.selectedCoordinate (.wordBinary .equal width))) +
            duration (.classicalOperation (BitWord.selectedCoordinate (.wordBinary .sub width)))) +
          DepthExpr.depthEval duration (selected.eventDepth BitWord.model services) := by
  let before := Comparison.prepareRecord (oracles := oracles) (services := services)
    source scratch.negative scratch.isZero store
  have actual := Classical.choose_spec (Comparison.code_record_resources
    (oracles := oracles) (operations := BitWord.model) (services := services)
    layout wide physical sameWires scratch.negativeRead scratch.zeroRead)
  constructor
  · exact congrArg₂ List.append
      (Comparison.prepare_events_literal (oracles := oracles) (services := services)
        source scratch.negative scratch.isZero before.2) (actual.events before.1)
  · intro duration
    exact congrArg₂ Nat.add
      (Comparison.prepare_depth_literal (oracles := oracles) (services := services)
        source scratch.negative scratch.isZero duration before.2) (actual.depth duration before.1)

/-- Quantum duration ignores exactly the separately recorded classical preparation costs. -/
lemma comparison_quantumTime (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (wordSafe : scratch.negative.key ∉ source.storageKeys)
    (flagSafe : scratch.isZero.key ∉ source.storageKeys)
    (separate : scratch.negative.key ≠ scratch.isZero.key) (store : Store ctx) :
    (Comparison.complete layout wide physical sameWires source
      scratch.negative scratch.isZero).depth
      Resource.Event.quantumDuration
      (comparisonRecord (oracles := oracles) (services := services)
        layout wide physical sameWires source scratch store).2 =
      DepthExpr.depthEval Resource.Event.quantumDuration
        ((native (oracles := oracles) physical sameWires
          (layout.comparisonGates wide (storedWord source store))).eventDepth
            BitWord.model services)
        := by
  have actual := (comparison_resources (oracles := oracles) (services := services)
    layout wide physical sameWires source scratch store).2 Resource.Event.quantumDuration
  have selected := comparisonWord_eq (oracles := oracles) (services := services)
    layout wide source scratch wordSafe flagSafe separate store
  simpa only [Resource.Event.quantumDuration_classicalOperation, Nat.zero_add, selected]
    using actual

/-- Count the actual classical-operation leaves without exchanging them for quantum resources. -/
def classicalOperations
    (events : List (Resource.Event (.quantum AlgorithmGate.model oracles BitWord.model services))) :
    Nat := (events.map Resource.Event.classicalOperationWeight).sum

private lemma classicalOperations_append
    (first second : List (Resource.Event
      (.quantum AlgorithmGate.model oracles BitWord.model services))) :
    classicalOperations (first ++ second) =
      classicalOperations first + classicalOperations second := by
  simp only [classicalOperations, List.map_append, List.sum_append]

private lemma native_classicalOperations (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (gates : List (GateSpec encoding)) :
    classicalOperations ((native (oracles := oracles) physical sameWires gates).eventTrace
      BitWord.model services) = 0 := by
  induction gates with
  | nil => rfl
  | cons gate rest ih =>
      change classicalOperations
        ((gate.program physical oracles).eventTrace BitWord.model services ++
        (native physical sameWires rest).eventTrace BitWord.model services) = 0
      rw [classicalOperations_append, ih, Nat.add_zero]
      cases gate <;> rfl

private lemma instruction_classicalOperations {records : Nat}
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin records → CWriteRef ctx (.finite 2))
    (instruction : Instruction encoding records)
    (path : (instruction.circuit (oracles := oracles) (operations := BitWord.model)
      (services := services) physical sameWires output).Path) :
    classicalOperations ((instruction.circuit physical sameWires output).eventTrace path) = 0 := by
  cases instruction with
  | native gates => exact native_classicalOperations physical sameWires gates
  | vent target index =>
      change classicalOperations
        ((EncodedBit.MeasuredUncompute.placedCircuit target physical ctx sameWires
          (Instruction.finiteOutput
            (EncodedBit.MeasuredUncompute.placedWire_qubit target physical ctx sameWires)
            (output index))
          BitWord.model services false).eventTrace path) = 0
      rcases EncodedBit.MeasuredUncompute.placedCircuit_eventTrace_cases target physical ctx
        sameWires _ path with first | second
      · rw [first]
        rfl
      · rw [second]
        rfl
  | phase target index =>
      rw [Instruction.phase_eventTrace]
      split <;> rfl

private lemma original_classicalOperations {records : Nat}
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin records → CWriteRef ctx (.finite 2)) :
    ∀ (word : List (Instruction encoding records))
      (path : (Instruction.wordCircuit (oracles := oracles) (operations := BitWord.model)
        (services := services) physical sameWires output word).Path),
    classicalOperations ((Instruction.wordCircuit physical sameWires output word).eventTrace path)
      = 0 := by
  intro word
  induction word with
  | nil => intros; rfl
  | cons instruction rest ih =>
      intro path
      change classicalOperations
        ((instruction.circuit (oracles := oracles) (operations := BitWord.model)
            (services := services) physical sameWires output).eventTrace path.1 ++
          (Instruction.wordCircuit physical sameWires output rest).eventTrace path.2) = 0
      rw [classicalOperations_append, instruction_classicalOperations, ih, Nat.zero_add]

/-- The actual complete adder emits no native classical-operation leaf on its recorded path. -/
lemma adder_classicalOperations (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : ∀ index, (output index).key ∉ source.storageKeys) (store : Store ctx)
    (outcomes : Adder.WideOutcomes layout physical sameWires) :
    classicalOperations ((Adder.wideCode layout wide physical sameWires source output).eventTrace
      (Adder.wideRecord (oracles := oracles) (operations := BitWord.model) (services := services)
        layout wide physical sameWires source output store outcomes).2) = 0 := by
  rw [(Adder.wideCode_resources_agree (oracles := oracles) (operations := BitWord.model)
    (services := services) layout wide physical sameWires source output separate store outcomes).1]
  exact original_classicalOperations physical sameWires output _ _

/-- The comparison's actual record pays exactly its three real classical instructions. -/
lemma comparison_classicalOperations (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (store : Store ctx) :
    classicalOperations ((Comparison.complete layout wide physical sameWires
        source scratch.negative scratch.isZero).eventTrace
      (comparisonRecord (oracles := oracles) (services := services)
        layout wide physical sameWires source scratch store).2) = 3 := by
  rw [(comparison_resources (oracles := oracles) (services := services)
    layout wide physical sameWires source scratch store).1,
    classicalOperations_append, native_classicalOperations, Nat.add_zero]
  rfl

/-- The actual five-stage body pays six classical operations, all in its two comparisons. -/
lemma body_classicalOperations (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : BodySeparated offset scratch output) (store : Store ctx)
    (outcomes : BodyOutcomes layout physical sameWires) :
    classicalOperations ((body layout wide physical sameWires offset scratch output).eventTrace
      (bodyRecord (oracles := oracles) (services := services)
        layout wide physical sameWires offset scratch output store outcomes).2) = 6 := by
  let before := comparisonRecord (oracles := oracles) (services := services)
    layout wide physical sameWires scratch.thresholdRead scratch store
  let first := Adder.wideRecord (oracles := oracles) (operations := BitWord.model)
    (services := services) layout.adderLayout wide physical sameWires offset output
    before.1 outcomes.2.1
  let second := Adder.wideRecord (oracles := oracles) (operations := BitWord.model)
    (services := services) layout.adderLayout wide physical sameWires scratch.negativeRead output
    first.1 outcomes.2.2.2.1
  let last := comparisonRecord (oracles := oracles) (services := services)
    layout wide physical sameWires offset scratch second.1
  change classicalOperations
    ((Comparison.complete layout wide physical sameWires scratch.thresholdRead
      scratch.negative scratch.isZero).eventTrace before.2 ++
      ((Adder.wideCode layout.adderLayout wide physical sameWires offset output).eventTrace
        first.2 ++
        ((native (oracles := oracles) physical sameWires layout.toggleFlagGates).eventTrace
          BitWord.model services ++
          ((Adder.wideCode layout.adderLayout wide physical sameWires scratch.negativeRead
            output).eventTrace second.2 ++
            (Comparison.complete layout wide physical sameWires offset scratch.negative
              scratch.isZero).eventTrace last.2)))) = 6
  simp only [classicalOperations_append]
  rw [comparison_classicalOperations,
    adder_classicalOperations layout.adderLayout wide physical sameWires offset output
      separate.output_source, native_classicalOperations,
    adder_classicalOperations layout.adderLayout wide physical sameWires scratch.negativeRead output
      (fun index => by simpa only [Scratch.negativeRead, CInputRef.storageKeys, List.mem_singleton]
        using separate.output_negative index), comparison_classicalOperations]

/-- The complete actual branch record pays two operations on zero and nine on the active arm. -/
lemma code_classicalOperations (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : BodySeparated offset scratch output) (store : Store ctx)
    (outcomes : CodeOutcomes layout physical sameWires) :
    classicalOperations
      ((code layout wide physical sameWires modulus offset scratch output).eventTrace
        (codeRecord (oracles := oracles) (services := services)
          layout wide physical sameWires modulus offset scratch output store outcomes).2) =
      match outcomes.2 with
      | .inl _ => 2
      | .inr _ => 9 := by
  rcases outcomes with ⟨ignored, selected⟩
  let tested := testRecord (oracles := oracles) (services := services) modulus offset scratch store
  cases selected with
  | inl zero =>
      change classicalOperations
        ((test modulus offset scratch).eventTrace tested.2 ++ []) = 2
      rw [List.append_nil, test_events]
      rfl
  | inr running =>
      let prepared := Native.step
        (model := .quantum AlgorithmGate.model oracles BitWord.model services)
        (allowAllocation := false) (differenceOp modulus offset scratch) tested.1
      change classicalOperations
        ((test modulus offset scratch).eventTrace tested.2 ++
          ((Native.leaf (model := .quantum AlgorithmGate.model oracles BitWord.model services)
            (allowAllocation := false) (differenceOp modulus offset scratch)).eventTrace
              prepared.2 ++
            (body layout wide physical sameWires offset scratch output).eventTrace
              (bodyRecord (oracles := oracles) (services := services)
                layout wide physical sameWires offset scratch output prepared.1 running.2).2)) = 9
      rw [classicalOperations_append, classicalOperations_append,
        body_classicalOperations layout wide physical sameWires offset scratch output separate,
        test_events, Native.leaf_eventTrace]
      rfl

private lemma original_resources (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (before middle after : List (GateSpec encoding))
    (first second : List (Instruction encoding (width - 2))) (store : Store ctx)
    (firstOutcomes : Instruction.WordOutcomes physical sameWires first)
    (secondOutcomes : Instruction.WordOutcomes physical sameWires second) :
    let firstRecord := Instruction.wordActualRecord (oracles := oracles)
      (operations := BitWord.model) (services := services)
      physical sameWires output first store firstOutcomes
    let secondRecord := Instruction.wordActualRecord (oracles := oracles)
      (operations := BitWord.model) (services := services)
      physical sameWires output second firstRecord.1 secondOutcomes
    let word := Instruction.native before ::
      (first ++ (Instruction.native middle :: (second ++ [Instruction.native after])))
    let outcomes : Instruction.WordOutcomes physical sameWires word :=
      ((), Instruction.appendOutcomes physical sameWires first
        (.native middle :: (second ++ [.native after])) firstOutcomes
        ((), Instruction.appendOutcomes physical sameWires second [.native after]
          secondOutcomes ((), ())))
    let actual := Instruction.wordActualRecord (oracles := oracles)
      (operations := BitWord.model) (services := services)
      physical sameWires output word store outcomes
    (Instruction.wordCircuit physical sameWires output word).eventTrace actual.2 =
        (native physical sameWires before).eventTrace BitWord.model services ++
          ((Instruction.wordCircuit physical sameWires output first).eventTrace firstRecord.2 ++
            ((native physical sameWires middle).eventTrace BitWord.model services ++
              ((Instruction.wordCircuit physical sameWires output second).eventTrace
                secondRecord.2 ++
                (native physical sameWires after).eventTrace BitWord.model services))) ∧
      ∀ duration, (Instruction.wordCircuit physical sameWires output word).depth duration actual.2 =
        DepthExpr.depthEval duration ((native physical sameWires before).eventDepth
          BitWord.model services) +
        ((Instruction.wordCircuit physical sameWires output first).depth duration firstRecord.2 +
          (DepthExpr.depthEval duration ((native physical sameWires middle).eventDepth
            BitWord.model services) +
            ((Instruction.wordCircuit physical sameWires output second).depth
              duration secondRecord.2 +
              DepthExpr.depthEval duration ((native physical sameWires after).eventDepth
                BitWord.model services)))) := by
  let firstRecord := Instruction.wordActualRecord (oracles := oracles)
    (operations := BitWord.model) (services := services)
    physical sameWires output first store firstOutcomes
  let secondRecord := Instruction.wordActualRecord (oracles := oracles)
    (operations := BitWord.model) (services := services)
    physical sameWires output second firstRecord.1 secondOutcomes
  have head := Adder.original_append_resources (oracles := oracles) (operations := BitWord.model)
    (services := services) physical sameWires output
    (.native middle :: (second ++ [.native after]))
    ((), Instruction.appendOutcomes physical sameWires second [.native after]
      secondOutcomes ((), ())) first store firstOutcomes
  have tail := Adder.original_append_resources (oracles := oracles) (operations := BitWord.model)
    (services := services) physical sameWires output [.native after] ((), ())
    second firstRecord.1 secondOutcomes
  constructor
  · have lastTrace := tail.1
    change _ = (Instruction.wordCircuit (oracles := oracles) (operations := BitWord.model)
      (services := services) physical sameWires output second).eventTrace secondRecord.2 ++
      ((native physical sameWires after).eventTrace BitWord.model services ++ []) at lastTrace
    rw [List.append_nil] at lastTrace
    have outer := congrArg (List.append
      ((native (oracles := oracles) physical sameWires before).eventTrace BitWord.model services))
      head.1
    refine outer.trans ?_
    exact congrArg (fun events =>
      (native (oracles := oracles) physical sameWires before).eventTrace BitWord.model services ++
        ((Instruction.wordCircuit (oracles := oracles) (operations := BitWord.model)
          (services := services) physical sameWires output first).eventTrace firstRecord.2 ++
          ((native physical sameWires middle).eventTrace BitWord.model services ++ events)))
      lastTrace
  · intro duration
    have lastDepth := tail.2 duration
    change _ = (Instruction.wordCircuit (oracles := oracles) (operations := BitWord.model)
      (services := services) physical sameWires output second).depth duration secondRecord.2 +
      (DepthExpr.depthEval duration ((native physical sameWires after).eventDepth
        BitWord.model services) + 0) at lastDepth
    rw [Nat.add_zero] at lastDepth
    have outer := congrArg (Nat.add
      (DepthExpr.depthEval duration
        ((native (oracles := oracles) physical sameWires before).eventDepth
        BitWord.model services))) (head.2 duration)
    refine outer.trans ?_
    exact congrArg (fun depth =>
      DepthExpr.depthEval duration
        ((native (oracles := oracles) physical sameWires before).eventDepth
        BitWord.model services) +
        ((Instruction.wordCircuit (oracles := oracles) (operations := BitWord.model)
          (services := services) physical sameWires output first).depth duration firstRecord.2 +
          (DepthExpr.depthEval duration ((native physical sameWires middle).eventDepth
            BitWord.model services) + depth))) lastDepth

/-- Keep gates, quantum queries, preparation and measurements in their actual order. -/
def quantumEvents {model : ExecutionModel} (events : List (Resource.Event model)) :
    List (Resource.Event model) := events.filter fun event => match event with
  | .classicalOperation _ | .classicalQuery _ => false
  | _ => true

private lemma quantumEvents_append {model : ExecutionModel}
    (first second : List (Resource.Event model)) :
    quantumEvents (first ++ second) = quantumEvents first ++ quantumEvents second :=
  List.filter_append _ _

/-- Removing only classical events exposes exactly the comparison's actually selected gates. -/
lemma comparison_quantumEvents (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (wordSafe : scratch.negative.key ∉ source.storageKeys)
    (flagSafe : scratch.isZero.key ∉ source.storageKeys)
    (separate : scratch.negative.key ≠ scratch.isZero.key) (store : Store ctx) :
    quantumEvents ((Comparison.complete layout wide physical sameWires source
      scratch.negative scratch.isZero).eventTrace
      (comparisonRecord (oracles := oracles) (services := services)
        layout wide physical sameWires source scratch store).2) =
      quantumEvents ((native (oracles := oracles) physical sameWires
        (layout.comparisonGates wide (storedWord source store))).eventTrace BitWord.model services)
        := by
  rw [(comparison_resources (oracles := oracles) (services := services)
    layout wide physical sameWires source scratch store).1, quantumEvents_append,
    comparisonWord_eq layout wide source scratch wordSafe flagSafe separate]
  rfl

/-- The same two physical outcomes give the original quantum event sequence and quantum duration.
-/
lemma body_quantumResources (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : BodySeparated offset scratch output) (store : Store ctx)
    (outcomes : BodyOutcomes layout physical sameWires) :
    let actual := bodyRecord (oracles := oracles) (services := services)
      layout wide physical sameWires offset scratch output store outcomes
    let word := originalBodyWord layout wide (storedWord scratch.thresholdRead store)
      (storedWord offset store)
    let old := Instruction.wordActualRecord (oracles := oracles) (operations := BitWord.model)
      (services := services) physical sameWires output word
      (comparisonRecord (oracles := oracles) (services := services)
        layout wide physical sameWires scratch.thresholdRead scratch store).1
      (originalBodyOutcomes layout wide physical sameWires
        (storedWord scratch.thresholdRead store) (storedWord offset store) outcomes)
    quantumEvents ((body layout wide physical sameWires offset scratch output).eventTrace
      actual.2) = quantumEvents ((Instruction.wordCircuit physical sameWires output word).eventTrace
        old.2) ∧
      (body layout wide physical sameWires offset scratch output).depth
        Resource.Event.quantumDuration actual.2 =
      (Instruction.wordCircuit physical sameWires output word).depth
        Resource.Event.quantumDuration old.2 := by
  let before := comparisonRecord (oracles := oracles) (services := services)
    layout wide physical sameWires scratch.thresholdRead scratch store
  let first := Adder.wideRecord (oracles := oracles) (operations := BitWord.model)
    (services := services) layout.adderLayout wide physical sameWires offset output
    before.1 outcomes.2.1
  let second := Adder.wideRecord (oracles := oracles) (operations := BitWord.model)
    (services := services) layout.adderLayout wide physical sameWires scratch.negativeRead output
    first.1 outcomes.2.2.2.1
  have firstRead : storedWord offset before.1 = storedWord offset store := by
    unfold storedWord
    rw [comparisonRecord_read layout wide physical sameWires scratch.thresholdRead scratch
      offset separate.negative_source separate.flag_source]
  have negativeRead : storedWord scratch.negativeRead first.1 =
      -storedWord scratch.thresholdRead store :=
    secondAdder_read layout wide physical sameWires offset scratch output separate
      store outcomes.2.1
  have lastRead : storedWord offset second.1 = storedWord offset store := by
    unfold storedWord
    rw [adderRecord_read layout.adderLayout wide physical sameWires scratch.negativeRead
      output offset separate.output_source,
      adderRecord_read layout.adderLayout wide physical sameWires offset
        output offset separate.output_source]
    exact congrArg (fun value => match value with
      | CShape.Value.unsignedWord actual => BitVec.ofFin actual)
      (comparisonRecord_read layout wide physical sameWires scratch.thresholdRead scratch
        offset separate.negative_source separate.flag_source store)
  have firstResources := Adder.wideCode_resources_agree (oracles := oracles)
    (operations := BitWord.model) (services := services)
    layout.adderLayout wide physical sameWires offset output separate.output_source
    before.1 outcomes.2.1
  dsimp only at firstResources
  rw [firstRead] at firstResources
  have firstStore := Adder.wideRecord_store_agrees (oracles := oracles)
    (operations := BitWord.model) (services := services)
    layout.adderLayout wide physical sameWires offset output before.1 outcomes.2.1
  rw [firstRead] at firstStore
  have secondResources := Adder.wideCode_resources_agree (oracles := oracles)
    (operations := BitWord.model) (services := services)
    layout.adderLayout wide physical sameWires scratch.negativeRead output
    (fun index => by simpa only [Scratch.negativeRead, CInputRef.storageKeys, List.mem_singleton]
      using separate.output_negative index) first.1 outcomes.2.2.2.1
  dsimp only at secondResources
  rw [negativeRead] at secondResources
  let secondWord := Adder.originalWord layout.adderLayout wide
    (-storedWord scratch.thresholdRead store)
  let secondOutcomes := Adder.originalOutcomes layout.adderLayout wide physical sameWires
    (-storedWord scratch.thresholdRead store) outcomes.2.2.2.1
  have secondTrace := secondResources.1.trans (congrArg (fun current : Store ctx =>
    (Instruction.wordCircuit (oracles := oracles) (operations := BitWord.model)
      (services := services) physical sameWires output secondWord).eventTrace
      (Instruction.wordActualRecord (oracles := oracles) (operations := BitWord.model)
        (services := services) physical sameWires output secondWord current secondOutcomes).2)
        firstStore)
  have secondDepth := (secondResources.2 Resource.Event.quantumDuration).trans
    (congrArg (fun current : Store ctx =>
      (Instruction.wordCircuit (oracles := oracles) (operations := BitWord.model)
        (services := services) physical sameWires output secondWord).depth
        Resource.Event.quantumDuration
        (Instruction.wordActualRecord (oracles := oracles) (operations := BitWord.model)
          (services := services) physical sameWires output secondWord current secondOutcomes).2)
          firstStore)
  have thresholdWord : scratch.negative.key ∉ scratch.thresholdRead.storageKeys := by
    simpa only [Scratch.thresholdRead, CInputRef.storageKeys, List.mem_singleton]
      using separate.negative_threshold
  have thresholdFlag : scratch.isZero.key ∉ scratch.thresholdRead.storageKeys := by
    simpa only [Scratch.thresholdRead, CInputRef.storageKeys, List.mem_singleton]
      using separate.flag_threshold
  have beforeTrace := comparison_quantumEvents (oracles := oracles) (services := services)
    layout wide physical sameWires scratch.thresholdRead scratch thresholdWord thresholdFlag
    separate.negative_flag store
  have beforeDepth := comparison_quantumTime (oracles := oracles) (services := services)
    layout wide physical sameWires scratch.thresholdRead scratch thresholdWord thresholdFlag
    separate.negative_flag store
  have lastTrace := comparison_quantumEvents (oracles := oracles) (services := services)
    layout wide physical sameWires offset scratch separate.negative_source separate.flag_source
    separate.negative_flag second.1
  have lastDepth := comparison_quantumTime (oracles := oracles) (services := services)
    layout wide physical sameWires offset scratch separate.negative_source separate.flag_source
    separate.negative_flag second.1
  rw [lastRead] at lastTrace lastDepth
  have joined := original_resources (oracles := oracles) (services := services)
    physical sameWires output
    (layout.comparisonGates wide (storedWord scratch.thresholdRead store)) layout.toggleFlagGates
    (layout.comparisonGates wide (storedWord offset store))
    (Adder.originalWord layout.adderLayout wide (storedWord offset store)) secondWord before.1
    (Adder.originalOutcomes layout.adderLayout wide physical sameWires
      (storedWord offset store) outcomes.2.1) secondOutcomes
  dsimp only at joined ⊢
  constructor
  · have factors := congrArg₂ List.append beforeTrace
      (congrArg₂ List.append (congrArg quantumEvents firstResources.1)
        (congrArg (List.append
          (quantumEvents ((native (oracles := oracles) physical sameWires
            layout.toggleFlagGates).eventTrace BitWord.model services)))
          (congrArg₂ List.append (congrArg quantumEvents secondTrace) lastTrace)))
    have oldFactors := congrArg quantumEvents joined.1
    simp only [quantumEvents_append] at oldFactors
    have complete := factors.trans oldFactors.symm
    change quantumEvents
      ((Comparison.complete layout wide physical sameWires scratch.thresholdRead
        scratch.negative scratch.isZero).eventTrace before.2 ++
        ((Adder.wideCode layout.adderLayout wide physical sameWires offset output).eventTrace
          first.2 ++
          ((native (oracles := oracles) physical sameWires layout.toggleFlagGates).eventTrace
            BitWord.model services ++
            ((Adder.wideCode layout.adderLayout wide physical sameWires scratch.negativeRead
              output).eventTrace second.2 ++
              (Comparison.complete layout wide physical sameWires offset scratch.negative
                scratch.isZero).eventTrace
                (comparisonRecord (oracles := oracles) (services := services)
                  layout wide physical sameWires offset scratch second.1).2)))) = _
    simp only [quantumEvents_append]
    exact complete
  · exact (congrArg₂ Nat.add beforeDepth
      (congrArg₂ Nat.add (firstResources.2 Resource.Event.quantumDuration)
        (congrArg (Nat.add (DepthExpr.depthEval Resource.Event.quantumDuration
          ((native (oracles := oracles) physical sameWires layout.toggleFlagGates).eventDepth
            BitWord.model services))) (congrArg₂ Nat.add secondDepth lastDepth)))).trans
      (joined.2 Resource.Event.quantumDuration).symm

private lemma original_resources_transport {records : Nat}
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin records → CWriteRef ctx (.finite 2))
    (word target : List (Instruction encoding records)) (same : word = target)
    (store : Store ctx) (outcomes : Instruction.WordOutcomes physical sameWires word) :
    let original := Instruction.wordActualRecord (oracles := oracles)
      (operations := BitWord.model) (services := services)
      physical sameWires output word store outcomes
    let transported := Instruction.wordActualRecord (oracles := oracles)
      (operations := BitWord.model) (services := services)
      physical sameWires output target store
      (Eq.mp (congrArg (Instruction.WordOutcomes physical sameWires) same) outcomes)
    (Instruction.wordCircuit physical sameWires output word).eventTrace original.2 =
        (Instruction.wordCircuit physical sameWires output target).eventTrace transported.2 ∧
      (Instruction.wordCircuit physical sameWires output word).depth
        Resource.Event.quantumDuration original.2 =
      (Instruction.wordCircuit physical sameWires output target).depth
        Resource.Event.quantumDuration transported.2 := by
  cases same
  exact ⟨rfl, rfl⟩

/-- The zero arm has no quantum events or quantum duration; its two paid writes remain. -/
lemma code_quantumResources_zero (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (store : Store ctx) :
    let program := code (oracles := oracles) (services := services)
      layout wide physical sameWires modulus offset scratch output
    let actual := codeRecord (oracles := oracles) (services := services)
      layout wide physical sameWires modulus offset scratch output store ((), .inl ())
    quantumEvents (program.eventTrace actual.2) = [] ∧
      program.depth Resource.Event.quantumDuration actual.2 = 0 := by
  let tested := testRecord (oracles := oracles) (services := services) modulus offset scratch store
  constructor
  · change quantumEvents ((test modulus offset scratch).eventTrace tested.2 ++ []) = []
    rw [List.append_nil, test_events]
    rfl
  · change (test modulus offset scratch).depth Resource.Event.quantumDuration tested.2 + 0 = 0
    rw [test_depth]
    rfl

/-- Actual active paths have the old modular row's quantum resources at the two original inputs.
The witness transports the identical two physical outcome tuples; all extra classical writes
remain in the actual path and are counted by `code_classicalOperations`.
-/
lemma code_quantumResources_nonzero (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : Separated modulus offset scratch output) (store : Store ctx)
    (nonzero : storedWord offset store ≠ 0)
    (outcomes : Unit × BodyOutcomes layout physical sameWires) :
    let program := code (oracles := oracles) (services := services)
      layout wide physical sameWires modulus offset scratch output
    let actual := codeRecord (oracles := oracles) (services := services)
      layout wide physical sameWires modulus offset scratch output store ((), .inr outcomes)
    let oldWord := layout.modularWord wide (storedWord modulus store) (storedWord offset store)
    let prepared := bodyInput (oracles := oracles) (services := services)
      modulus offset scratch store
    let initial := (comparisonRecord (oracles := oracles) (services := services)
      layout wide physical sameWires scratch.thresholdRead scratch prepared).1
    ∃ originalOutcomes : Instruction.WordOutcomes physical sameWires oldWord,
      let original := Instruction.wordActualRecord (oracles := oracles)
        (operations := BitWord.model) (services := services)
        physical sameWires output oldWord initial originalOutcomes
      quantumEvents (program.eventTrace actual.2) =
        quantumEvents ((Instruction.wordCircuit physical sameWires output oldWord).eventTrace
          original.2) ∧
      program.depth Resource.Event.quantumDuration actual.2 =
        (Instruction.wordCircuit physical sameWires output oldWord).depth
          Resource.Event.quantumDuration original.2 := by
  let current := bodyInput (oracles := oracles) (services := services) modulus offset scratch store
  let initial := (comparisonRecord (oracles := oracles) (services := services)
    layout wide physical sameWires scratch.thresholdRead scratch current).1
  let original := originalBodyWord layout wide (storedWord scratch.thresholdRead current)
    (storedWord offset current)
  let target := layout.modularWord wide (storedWord modulus store) (storedWord offset store)
  have retained : storedWord offset current = storedWord offset store :=
    bodyInput_offset (oracles := oracles) (services := services)
      modulus offset scratch output separate store
  have difference : storedWord scratch.thresholdRead current =
      storedWord modulus store - storedWord offset store :=
    bodyInput_threshold (oracles := oracles) (services := services)
      modulus offset scratch output separate store
  have same : original = target := by
    change originalBodyWord layout wide (storedWord scratch.thresholdRead current)
      (storedWord offset current) = target
    rw [originalBodyWord_eq layout wide _ _ (by simpa only [retained] using nonzero),
      difference, retained, sub_add_cancel]
  let oldOutcomes := originalBodyOutcomes layout wide physical sameWires
    (storedWord scratch.thresholdRead current) (storedWord offset current) outcomes.2
  refine ⟨Eq.mp (congrArg (Instruction.WordOutcomes physical sameWires) same) oldOutcomes, ?_⟩
  have transported := original_resources_transport (oracles := oracles) (services := services)
    physical sameWires output original target same initial oldOutcomes
  have resources := body_quantumResources (oracles := oracles) (services := services)
    layout wide physical sameWires offset scratch output separate.toBodySeparated
    current outcomes.2
  let tested := testRecord (oracles := oracles) (services := services) modulus offset scratch store
  let paid := Native.step (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    (allowAllocation := false) (differenceOp modulus offset scratch) tested.1
  constructor
  · change quantumEvents ((test modulus offset scratch).eventTrace tested.2 ++
      ((Native.leaf (model := .quantum AlgorithmGate.model oracles BitWord.model services)
        (allowAllocation := false) (differenceOp modulus offset scratch)).eventTrace paid.2 ++
      (body layout wide physical sameWires offset scratch output).eventTrace
        (bodyRecord (oracles := oracles) (services := services)
          layout wide physical sameWires offset scratch output current outcomes.2).2)) = _
    rw [test_events, Native.leaf_eventTrace]
    change quantumEvents ((body layout wide physical sameWires offset scratch output).eventTrace
      (bodyRecord (oracles := oracles) (services := services)
        layout wide physical sameWires offset scratch output current outcomes.2).2) = _
    exact resources.1.trans (congrArg quantumEvents transported.1)
  · change (test modulus offset scratch).depth Resource.Event.quantumDuration tested.2 +
      ((Native.leaf (model := .quantum AlgorithmGate.model oracles BitWord.model services)
        (allowAllocation := false) (differenceOp modulus offset scratch)).depth
          Resource.Event.quantumDuration paid.2 +
        (body layout wide physical sameWires offset scratch output).depth
          Resource.Event.quantumDuration
          (bodyRecord (oracles := oracles) (services := services)
            layout wide physical sameWires offset scratch output current outcomes.2).2) = _
    rw [test_depth, Comparison.native_leaf_depth]
    change 0 + (0 + (body layout wide physical sameWires offset scratch output).depth
      Resource.Event.quantumDuration (bodyRecord (oracles := oracles) (services := services)
        layout wide physical sameWires offset scratch output current outcomes.2).2) = _
    rw [Nat.zero_add, Nat.zero_add]
    exact resources.2.trans transported.2

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction
