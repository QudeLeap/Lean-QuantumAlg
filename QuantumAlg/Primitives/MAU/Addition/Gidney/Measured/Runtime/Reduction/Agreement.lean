/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Execution
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Reduction.Coherent
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Syntax.Record.Readout
import Mathlib.Data.BitVec

/-!
# Actual operand reads and original measured-row agreement

The two real measurement records preserve every separately addressed input.
The second adder's offset is established by the first comparator's paid
preparation, not by a new action premise or free mathematical assignment.
Structural separation is a later fresh allocator's obligation.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction

noncomputable section

open Execution EncodedBit

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}

/-- Only addresses used by the actual writes occur in this internal separation condition. -/
structure BodySeparated (offset : CInputRef ctx (.unsignedWord width))
    (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) : Prop where
  negative_source : scratch.negative.key ∉ offset.storageKeys
  flag_source : scratch.isZero.key ∉ offset.storageKeys
  negative_threshold : scratch.negative.key ≠ scratch.threshold.key
  flag_threshold : scratch.isZero.key ≠ scratch.threshold.key
  negative_flag : scratch.negative.key ≠ scratch.isZero.key
  output_source : ∀ index, (output index).key ∉ offset.storageKeys
  output_negative : ∀ index, (output index).key ≠ scratch.negative.key

/-- The comparison's full returned Store is exactly its three paid chronological writes. -/
lemma comparisonRecord_store (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (store : Store ctx) :
    (comparisonRecord (oracles := oracles) (services := services)
      layout wide physical sameWires source scratch store).1 =
      Comparison.preparedStore source scratch.negative scratch.isZero store := rfl

/-- All actual comparator writes preserve every external read outside its two written keys. -/
lemma comparisonRecord_read {shape : CShape}
    (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (observed : CInputRef ctx shape)
    (wordSafe : scratch.negative.key ∉ observed.storageKeys)
    (flagSafe : scratch.isZero.key ∉ observed.storageKeys) (store : Store ctx) :
    (comparisonRecord (oracles := oracles) (services := services)
      layout wide physical sameWires source scratch store).1.read observed =
        store.read observed := by
  rw [comparisonRecord_store, Comparison.preparedStore,
    Store.read_applyOp_of_not_mem_storageKeys _ _ _ wordSafe, Comparison.testedStore,
    Store.read_applyOp_of_not_mem_storageKeys _ _ _ flagSafe, Comparison.clearedStore,
    Store.read_applyOp_of_not_mem_storageKeys _ _ _ wordSafe]

/-- Real prepared reads select precisely the original comparison operator at the actual source. -/
lemma comparisonWord_eq (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (source : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (wordSafe : scratch.negative.key ∉ source.storageKeys)
    (flagSafe : scratch.isZero.key ∉ source.storageKeys)
    (separate : scratch.negative.key ≠ scratch.isZero.key) (store : Store ctx) :
    comparisonWord (oracles := oracles) (services := services) layout wide source scratch store =
      layout.comparisonGates wide (storedWord source store) :=
  Comparison.complete_selectedWord layout wide source scratch.negative scratch.isZero
    wordSafe flagSafe separate store

/-- The second offset is read directly from the first comparator's actual negative scratch. -/
lemma comparisonRecord_negative (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (wordSafe : scratch.negative.key ∉ source.storageKeys)
    (flagSafe : scratch.isZero.key ∉ source.storageKeys)
    (separate : scratch.negative.key ≠ scratch.isZero.key) (store : Store ctx) :
    storedWord scratch.negativeRead (comparisonRecord (oracles := oracles) (services := services)
      layout wide physical sameWires source scratch store).1 = -storedWord source store :=
  Comparison.preparedStore_negative source scratch.negative scratch.isZero
    wordSafe flagSafe separate store

private lemma actualWord_read {records : Nat} {shape : CShape}
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin records → CWriteRef ctx (.finite 2)) (observed : CInputRef ctx shape)
    (separate : ∀ index, (output index).key ∉ observed.storageKeys) :
    ∀ (word : List (Instruction encoding records)) (store : Store ctx)
      (outcomes : Instruction.WordOutcomes physical sameWires word),
    (Instruction.wordActualRecord (oracles := oracles) (operations := BitWord.model)
      (services := services) physical sameWires output word store outcomes).1.read observed =
        store.read observed := by
  intro word
  induction word with
  | nil => intros; rfl
  | cons instruction rest ih =>
      intro store outcomes
      change (Instruction.wordActualRecord (oracles := oracles) (operations := BitWord.model)
        (services := services) physical sameWires output rest
        (instruction.actualRecord (oracles := oracles) (operations := BitWord.model)
          (services := services) physical sameWires output store outcomes.1).1 outcomes.2).1.read
            observed = _
      rw [ih]
      cases instruction with
      | native => rfl
      | phase => rfl
      | vent target index =>
          apply Store.read_write_of_not_mem_storageKeys
          simpa only [Instruction.finiteOutput_key] using separate index

/-- The complete measured adder preserves every structurally separate read, not only its operand. -/
lemma adderRecord_read {shape : CShape} (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (observed : CInputRef ctx shape)
    (separate : ∀ index, (output index).key ∉ observed.storageKeys) (store : Store ctx)
    (outcomes : Adder.WideOutcomes layout physical sameWires) :
    (Adder.wideRecord (oracles := oracles) (operations := BitWord.model) (services := services)
      layout wide physical sameWires source output store outcomes).1.read observed =
        store.read observed := by
  rw [Adder.wideRecord_store_agrees]
  exact actualWord_read physical sameWires output observed separate _ _ _

/-- The first real measured addition retains the actual negative threshold for the second one. -/
lemma secondAdder_read (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : BodySeparated offset scratch output) (store : Store ctx)
    (outcomes : Adder.WideOutcomes layout.adderLayout physical sameWires) :
    storedWord scratch.negativeRead
      (Adder.wideRecord (oracles := oracles) (operations := BitWord.model) (services := services)
        layout.adderLayout wide physical sameWires offset output
        (comparisonRecord (oracles := oracles) (services := services)
          layout wide physical sameWires scratch.thresholdRead scratch store).1 outcomes).1 =
      -storedWord scratch.thresholdRead store := by
  have retained := adderRecord_read (oracles := oracles) (services := services)
    layout.adderLayout wide physical sameWires offset output scratch.negativeRead
    (fun index => by simpa only [Scratch.negativeRead, CInputRef.storageKeys,
      List.mem_singleton] using separate.output_negative index)
    (comparisonRecord (oracles := oracles) (services := services)
      layout wide physical sameWires scratch.thresholdRead scratch store).1 outcomes
  have actual := comparisonRecord_negative (oracles := oracles) (services := services)
    layout wide physical sameWires scratch.thresholdRead scratch
    (by simpa only [Scratch.thresholdRead, CInputRef.storageKeys, List.mem_singleton]
      using separate.negative_threshold)
    (by simpa only [Scratch.thresholdRead, CInputRef.storageKeys, List.mem_singleton]
      using separate.flag_threshold) separate.negative_flag store
  unfold storedWord at actual ⊢
  rw [retained]
  exact actual

/-- A theorem-side listing of the five original quantum factors at two actual operand reads. -/
def originalBodyWord (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (threshold offset : BitVec width) : List (Instruction encoding (width - 2)) :=
  .native (layout.comparisonGates wide threshold) ::
    (Adder.originalWord layout.adderLayout wide offset ++
      (.native layout.toggleFlagGates ::
        (Adder.originalWord layout.adderLayout wide (-threshold) ++
          [.native (layout.comparisonGates wide offset)])))

/-- The original word receives exactly the same two chronological physical outcome tuples. -/
def originalBodyOutcomes (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (threshold offset : BitVec width) (outcomes : BodyOutcomes layout physical sameWires) :
    Instruction.WordOutcomes physical sameWires (originalBodyWord layout wide threshold offset) :=
  ((), Instruction.appendOutcomes physical sameWires
    (Adder.originalWord layout.adderLayout wide offset)
    (.native layout.toggleFlagGates ::
      (Adder.originalWord layout.adderLayout wide (-threshold) ++
        [.native (layout.comparisonGates wide offset)]))
    (Adder.originalOutcomes layout.adderLayout wide physical sameWires offset outcomes.2.1)
    ((), Instruction.appendOutcomes physical sameWires
      (Adder.originalWord layout.adderLayout wide (-threshold))
      [.native (layout.comparisonGates wide offset)]
      (Adder.originalOutcomes layout.adderLayout wide physical sameWires
        (-threshold) outcomes.2.2.2.1) ((), ())))

private lemma original_product {records : Nat} (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin records → CWriteRef ctx (.finite 2))
    (environment : oracles.Interpretation) (Reference : Register)
    (before middle after : List (GateSpec encoding))
    (first second : List (Instruction encoding records)) (store : Store ctx)
    (firstOutcomes : Instruction.WordOutcomes physical sameWires first)
    (secondOutcomes : Instruction.WordOutcomes physical sameWires second) :
    Instruction.wordActualKraus (operations := BitWord.model) (services := services)
      physical sameWires output environment Reference
      (.native before :: (first ++ (.native middle :: (second ++ [.native after])))) store
      ((), Instruction.appendOutcomes physical sameWires first
        (.native middle :: (second ++ [.native after])) firstOutcomes
        ((), Instruction.appendOutcomes physical sameWires second [.native after]
          secondOutcomes ((), ()))) =
      (UnitaryOperator.prodTensor ((native physical sameWires after).matrix environment)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference)) *
      Instruction.wordActualKraus (operations := BitWord.model) (services := services)
        physical sameWires output environment Reference second
        (Instruction.wordActualRecord (oracles := oracles) (operations := BitWord.model)
          (services := services) physical sameWires output first store firstOutcomes).1
        secondOutcomes *
      (UnitaryOperator.prodTensor ((native physical sameWires middle).matrix environment)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference)) *
      Instruction.wordActualKraus (operations := BitWord.model) (services := services)
        physical sameWires output environment Reference first store firstOutcomes *
      (UnitaryOperator.prodTensor ((native physical sameWires before).matrix environment)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference)) := by
  have head := Instruction.wordActualKraus_append (operations := BitWord.model)
    (services := services) physical sameWires output environment Reference first
    (.native middle :: (second ++ [.native after])) store firstOutcomes
    ((), Instruction.appendOutcomes physical sameWires second [.native after]
      secondOutcomes ((), ()))
  have tail := Instruction.wordActualKraus_append (operations := BitWord.model)
    (services := services) physical sameWires output environment Reference second
    [.native after]
    (Instruction.wordActualRecord (oracles := oracles) (operations := BitWord.model)
      (services := services) physical sameWires output first store firstOutcomes).1
    secondOutcomes ((), ())
  simp only [Instruction.wordActualKraus, Instruction.actualKraus, one_mul] at tail
  have middleEquation := congrArg
    (fun value : HilbertOperator (ctx.register.prod Reference) =>
      (value * (UnitaryOperator.prodTensor ((native physical sameWires middle).matrix environment)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))) *
        Instruction.wordActualKraus (operations := BitWord.model) (services := services)
          physical sameWires output environment Reference first store firstOutcomes) tail
  have combined := head.trans middleEquation
  exact congrArg (fun value : HilbertOperator (ctx.register.prod Reference) => value *
    (UnitaryOperator.prodTensor ((native physical sameWires before).matrix environment)
      (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))) combined

/-- Actual operands and real recorded outcomes give the original full five-factor operator. -/
lemma bodyKraus_agrees (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : BodySeparated offset scratch output)
    (environment : oracles.Interpretation) (Reference : Register) (store : Store ctx)
    (outcomes : BodyOutcomes layout physical sameWires) :
    bodyKraus (oracles := oracles) (services := services) layout wide physical sameWires
      offset scratch output environment Reference store outcomes =
      Instruction.wordActualKraus (operations := BitWord.model) (services := services)
        physical sameWires output environment Reference
        (originalBodyWord layout wide (storedWord scratch.thresholdRead store)
          (storedWord offset store))
        (comparisonRecord (oracles := oracles) (services := services)
          layout wide physical sameWires scratch.thresholdRead scratch store).1
        (originalBodyOutcomes layout wide physical sameWires
          (storedWord scratch.thresholdRead store) (storedWord offset store) outcomes) := by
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
  have firstOperator := Adder.wideKraus_agrees (operations := BitWord.model) (services := services)
    layout.adderLayout wide physical sameWires offset output separate.output_source
    environment Reference before.1 outcomes.2.1
  rw [firstRead] at firstOperator
  have firstStore := Adder.wideRecord_store_agrees (oracles := oracles)
    (operations := BitWord.model) (services := services)
    layout.adderLayout wide physical sameWires offset output before.1 outcomes.2.1
  rw [firstRead] at firstStore
  have secondOperator := Adder.wideKraus_agrees (operations := BitWord.model)
    (services := services) layout.adderLayout wide physical sameWires scratch.negativeRead output
    (fun index => by simpa only [Scratch.negativeRead, CInputRef.storageKeys, List.mem_singleton]
      using separate.output_negative index) environment Reference first.1 outcomes.2.2.2.1
  rw [negativeRead] at secondOperator
  have secondAtOriginal := secondOperator.trans (congrArg (fun current : Store ctx =>
    Instruction.wordActualKraus (operations := BitWord.model) (services := services)
      physical sameWires output environment Reference
      (Adder.originalWord layout.adderLayout wide (-storedWord scratch.thresholdRead store))
      current (Adder.originalOutcomes layout.adderLayout wide physical sameWires
        (-storedWord scratch.thresholdRead store) outcomes.2.2.2.1)) firstStore)
  have firstComparison := comparisonWord_eq (oracles := oracles) (services := services)
    layout wide scratch.thresholdRead scratch
    (by simpa only [Scratch.thresholdRead, CInputRef.storageKeys, List.mem_singleton]
      using separate.negative_threshold)
    (by simpa only [Scratch.thresholdRead, CInputRef.storageKeys, List.mem_singleton]
      using separate.flag_threshold) separate.negative_flag store
  have lastComparison := comparisonWord_eq (oracles := oracles) (services := services)
    layout wide offset scratch separate.negative_source separate.flag_source
    separate.negative_flag second.1
  rw [lastRead] at lastComparison
  have nativeFirst := congrArg (fun gates : List (GateSpec encoding) =>
    (UnitaryOperator.prodTensor ((native physical sameWires gates).matrix environment)
      (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference)))
    firstComparison
  have nativeLast := congrArg (fun gates : List (GateSpec encoding) =>
    (UnitaryOperator.prodTensor ((native physical sameWires gates).matrix environment)
      (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference)))
    lastComparison
  have product := congrArg₂ (fun left right : HilbertOperator (ctx.register.prod Reference) =>
    left * right) nativeLast secondAtOriginal
  have middleProduct := congrArg (fun value : HilbertOperator (ctx.register.prod Reference) =>
    value * (UnitaryOperator.prodTensor
      ((native physical sameWires layout.toggleFlagGates).matrix environment)
      (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))) product
  have withFirst := congrArg₂ (fun left right : HilbertOperator (ctx.register.prod Reference) =>
    left * right) middleProduct firstOperator
  have complete := congrArg₂ (fun left right : HilbertOperator (ctx.register.prod Reference) =>
    left * right) withFirst nativeFirst
  exact complete.trans (original_product physical sameWires output environment Reference
    (layout.comparisonGates wide (storedWord scratch.thresholdRead store)) layout.toggleFlagGates
    (layout.comparisonGates wide (storedWord offset store))
    (Adder.originalWord layout.adderLayout wide (storedWord offset store))
    (Adder.originalWord layout.adderLayout wide (-storedWord scratch.thresholdRead store))
    before.1 (Adder.originalOutcomes layout.adderLayout wide physical sameWires
      (storedWord offset store) outcomes.2.1)
    (Adder.originalOutcomes layout.adderLayout wide physical sameWires
      (-storedWord scratch.thresholdRead store) outcomes.2.2.2.1)).symm

/-- The theorem-side five factors are exactly the original nonzero modular word. -/
lemma originalBodyWord_eq (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (threshold offset : BitVec width) (nonzero : offset ≠ 0) :
    originalBodyWord layout wide threshold offset =
      layout.modularWord wide (threshold + offset) offset := by
  have subtract : threshold + offset - offset = threshold := add_sub_cancel_right _ _
  have negative : offset - (threshold + offset) = -threshold := by
    rw [sub_add_eq_sub_sub_swap, sub_self, zero_sub]
  simp only [originalBodyWord, Adder.originalWord_eq, Measured.Reduction.Layout.modularWord,
    ite_eq_right nonzero, subtract, negative, List.cons_append, List.nil_append, List.append_assoc]

/-- The actual two-measurement body retains the original common scalar on all helper-clean inputs.
-/
lemma bodyKraus_coherent (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (bank : RecordBank ctx (width - 2)) (separate : BodySeparated offset scratch bank.output)
    (environment : oracles.Interpretation) (store : Store ctx)
    (nonzero : storedWord offset store ≠ 0) (outcomes : BodyOutcomes layout physical sameWires)
    {Reference : Register} {Index : Type} [Fintype Index]
    (state : Index → Data) (reference : Index → Reference.Index) (amplitude : Index → ℂ)
    (clean : ∀ index, layout.helpersClean (state index)) :
    (bodyKraus (oracles := oracles) (services := services) layout wide physical sameWires
      offset scratch bank.output environment Reference store outcomes).applyVec
      (HilbertVector.reindex
        ((basisOfEqualWires physical.toQuantum ctx.quantumLayout sameWires).prodCongr
          (Equiv.refl Reference.Index))
        (∑ index, amplitude index •
          (NormalizedVector.ket (R := Register.prod physical.toQuantum.register Reference)
            (physical.basisEquiv.symm (encoding.encode (state index)), reference index)).vec)) =
      HilbertVector.reindex
        ((basisOfEqualWires physical.toQuantum ctx.quantumLayout sameWires).prodCongr
          (Equiv.refl Reference.Index))
        (∑ index, (amplitude index * NormalizedVector.invSqrt2 ^ (2 * (width - 2))) •
          (NormalizedVector.ket (R := Register.prod physical.toQuantum.register Reference)
            (physical.basisEquiv.symm (encoding.encode (Instruction.wordLabel
              (layout.modularWord wide
                (storedWord scratch.thresholdRead store + storedWord offset store)
                (storedWord offset store)) (state index))), reference index)).vec) := by
  rw [bodyKraus_agrees layout wide physical sameWires offset scratch bank.output separate]
  let before := (comparisonRecord (oracles := oracles) (services := services)
    layout wide physical sameWires scratch.thresholdRead scratch store).1
  have word := originalBodyWord_eq layout wide (storedWord scratch.thresholdRead store)
    (storedWord offset store) nonzero
  let outcomesOriginal := originalBodyOutcomes layout wide physical sameWires
    (storedWord scratch.thresholdRead store) (storedWord offset store) outcomes
  have actual := layout.modularWord_recordCoherent_nonzero (oracles := oracles)
    (operations := BitWord.model) (services := services) wide
    (storedWord scratch.thresholdRead store + storedWord offset store)
    (storedWord offset store) nonzero physical sameWires bank environment before
    (Eq.mp (congrArg (Instruction.WordOutcomes physical sameWires) word) outcomesOriginal)
    Reference Index state reference amplitude clean
  have sameMatrix := Adder.original_kraus_transport (operations := BitWord.model)
    (services := services) physical sameWires bank.output environment Reference
    (originalBodyWord layout wide (storedWord scratch.thresholdRead store)
      (storedWord offset store))
    (layout.modularWord wide (storedWord scratch.thresholdRead store + storedWord offset store)
      (storedWord offset store)) word before outcomesOriginal
  let initial : HilbertVector (ctx.register.prod Reference) := HilbertVector.reindex
    ((basisOfEqualWires physical.toQuantum ctx.quantumLayout sameWires).prodCongr
      (Equiv.refl Reference.Index))
    (∑ index, amplitude index •
      (NormalizedVector.ket (R := Register.prod physical.toQuantum.register Reference)
        (physical.basisEquiv.symm (encoding.encode (state index)), reference index)).vec)
  exact (congrArg (fun operator : HilbertOperator (ctx.register.prod Reference) =>
    operator.applyVec initial) sameMatrix).symm.trans actual

/-- The whole paid prelude additionally protects both original input words from its scratch writes.
-/
structure Separated (modulus offset : CInputRef ctx (.unsignedWord width))
    (scratch : Scratch ctx width) (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    : Prop extends BodySeparated offset scratch output where
  threshold_source : scratch.threshold.key ∉ offset.storageKeys
  threshold_modulus : scratch.threshold.key ∉ modulus.storageKeys
  negative_modulus : scratch.negative.key ∉ modulus.storageKeys
  flag_modulus : scratch.isZero.key ∉ modulus.storageKeys
  output_modulus : ∀ index, (output index).key ∉ modulus.storageKeys

/-- This is the actual Store returned by the test and the paid nonzero-arm subtraction. -/
def bodyInput (modulus offset : CInputRef ctx (.unsignedWord width))
    (scratch : Scratch ctx width)
    (store : Store ctx) : Store ctx :=
  (ClassicalRoutines.CounterDispatch.Native.step
    (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    (allowAllocation := false)
    (differenceOp modulus offset scratch)
    (testRecord (oracles := oracles) (services := services) modulus offset scratch store).1).1

/-- Every real prelude write preserves the original offset read under structural separation. -/
lemma bodyInput_offset (modulus offset : CInputRef ctx (.unsignedWord width))
    (scratch : Scratch ctx width) (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : Separated modulus offset scratch output) (store : Store ctx) :
    storedWord offset (bodyInput (oracles := oracles) (services := services)
      modulus offset scratch store) = storedWord offset store := by
  change storedWord offset
    ((testedStore modulus offset scratch store).applyOp (differenceOp modulus offset scratch)) = _
  unfold storedWord
  rw [Store.read_applyOp_of_not_mem_storageKeys _ _ _ separate.threshold_source,
    testedStore_read modulus offset scratch offset separate.negative_source separate.flag_source]

/-- The real paid subtraction establishes exactly the original modulus-minus-offset threshold. -/
lemma bodyInput_threshold (modulus offset : CInputRef ctx (.unsignedWord width))
    (scratch : Scratch ctx width) (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : Separated modulus offset scratch output) (store : Store ctx) :
    storedWord scratch.thresholdRead (bodyInput (oracles := oracles) (services := services)
      modulus offset scratch store) = storedWord modulus store - storedWord offset store := by
  change storedWord scratch.thresholdRead
    ((testedStore modulus offset scratch store).applyOp (differenceOp modulus offset scratch)) = _
  rw [differenceOp_word]
  unfold storedWord
  rw [testedStore_read modulus offset scratch modulus
      separate.negative_modulus separate.flag_modulus,
    testedStore_read modulus offset scratch offset separate.negative_source separate.flag_source]

/-- The complete program selects exactly the zero-offset identity or the actual paid active body.
-/
lemma codeKraus_read (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (sourceSafe : scratch.negative.key ∉ offset.storageKeys)
    (environment : oracles.Interpretation) (Reference : Register) (store : Store ctx)
    (outcomes : CodeOutcomes layout physical sameWires) :
    codeKraus (oracles := oracles) (services := services) layout wide physical sameWires
      modulus offset scratch output environment Reference store outcomes =
      match outcomes.2 with
      | .inl _ => if storedWord offset store = 0 then 1 else 0
      | .inr running => if storedWord offset store = 0 then 0 else
        bodyKraus (oracles := oracles) (services := services) layout wide physical sameWires
          offset scratch output environment Reference
          (bodyInput (oracles := oracles) (services := services) modulus offset scratch store)
          running.2 := by
  have tested : ((testRecord (oracles := oracles) (services := services)
      modulus offset scratch store).1.read scratch.zeroRead).toBool =
      decide (storedWord offset store = 0) := by
    rw [testRecord_store, testedStore_flag modulus offset scratch sourceSafe]
    rfl
  rcases outcomes with ⟨ignored, selected⟩
  cases selected with
  | inl zero =>
      change (if ((testRecord (oracles := oracles) (services := services)
          modulus offset scratch store).1.read scratch.zeroRead).toBool then 1 else 0) = _
      rw [tested]
      simp only [decide_eq_true_eq]
  | inr running =>
      change (if ((testRecord (oracles := oracles) (services := services)
          modulus offset scratch store).1.read scratch.zeroRead).toBool then 0 else
        bodyKraus (oracles := oracles) (services := services) layout wide physical sameWires
          offset scratch output environment Reference
          (bodyInput (oracles := oracles) (services := services) modulus offset scratch store)
          running.2) = _
      rw [tested]
      simp only [decide_eq_true_eq]

/-- Every active actual full-code record has the original common scalar and original input modulus.
-/
lemma codeKraus_coherent_nonzero (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (bank : RecordBank ctx (width - 2))
    (separate : Separated modulus offset scratch bank.output)
    (environment : oracles.Interpretation) (store : Store ctx)
    (nonzero : storedWord offset store ≠ 0)
    (outcomes : Unit × BodyOutcomes layout physical sameWires)
    {Reference : Register} {Index : Type} [Fintype Index]
    (state : Index → Data) (reference : Index → Reference.Index) (amplitude : Index → ℂ)
    (clean : ∀ index, layout.helpersClean (state index)) :
    (codeKraus (oracles := oracles) (services := services) layout wide physical sameWires
      modulus offset scratch bank.output environment Reference store ((), .inr outcomes)).applyVec
      (HilbertVector.reindex
        ((basisOfEqualWires physical.toQuantum ctx.quantumLayout sameWires).prodCongr
          (Equiv.refl Reference.Index))
        (∑ index, amplitude index •
          (NormalizedVector.ket (R := Register.prod physical.toQuantum.register Reference)
            (physical.basisEquiv.symm (encoding.encode (state index)), reference index)).vec)) =
      HilbertVector.reindex
        ((basisOfEqualWires physical.toQuantum ctx.quantumLayout sameWires).prodCongr
          (Equiv.refl Reference.Index))
        (∑ index, (amplitude index * NormalizedVector.invSqrt2 ^ (2 * (width - 2))) •
          (NormalizedVector.ket (R := Register.prod physical.toQuantum.register Reference)
            (physical.basisEquiv.symm (encoding.encode (Instruction.wordLabel
              (layout.modularWord wide (storedWord modulus store) (storedWord offset store))
                (state index))), reference index)).vec) := by
  rw [codeKraus_read layout wide physical sameWires modulus offset scratch bank.output
    separate.negative_source, ite_eq_right nonzero]
  have retained := bodyInput_offset (oracles := oracles) (services := services)
    modulus offset scratch bank.output separate store
  have difference := bodyInput_threshold (oracles := oracles) (services := services)
    modulus offset scratch bank.output separate store
  have actual := bodyKraus_coherent (oracles := oracles) (services := services)
    layout wide physical sameWires offset scratch bank separate.toBodySeparated environment
    (bodyInput (oracles := oracles) (services := services) modulus offset scratch store)
    (by simpa only [retained] using nonzero) outcomes.2 state reference amplitude clean
  simpa only [retained, difference, sub_add_cancel, ite_eq_right nonzero] using actual

/-- Both outcome overwrites and both comparisons preserve every separate external structural read.
-/
lemma bodyRecord_read {shape : CShape} (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (observed : CInputRef ctx shape)
    (wordSafe : scratch.negative.key ∉ observed.storageKeys)
    (flagSafe : scratch.isZero.key ∉ observed.storageKeys)
    (outputSafe : ∀ index, (output index).key ∉ observed.storageKeys) (store : Store ctx)
    (outcomes : BodyOutcomes layout physical sameWires) :
    (bodyRecord (oracles := oracles) (services := services)
      layout wide physical sameWires offset scratch output store outcomes).1.read observed =
        store.read observed := by
  let before := comparisonRecord (oracles := oracles) (services := services)
    layout wide physical sameWires scratch.thresholdRead scratch store
  let first := Adder.wideRecord (oracles := oracles) (operations := BitWord.model)
    (services := services) layout.adderLayout wide physical sameWires offset output
    before.1 outcomes.2.1
  let second := Adder.wideRecord (oracles := oracles) (operations := BitWord.model)
    (services := services) layout.adderLayout wide physical sameWires scratch.negativeRead output
    first.1 outcomes.2.2.2.1
  have lastRead := comparisonRecord_read (oracles := oracles) (services := services)
    layout wide physical sameWires offset scratch observed wordSafe flagSafe second.1
  have secondRead := adderRecord_read (oracles := oracles) (services := services)
    layout.adderLayout wide physical sameWires scratch.negativeRead output observed outputSafe
    first.1 outcomes.2.2.2.1
  have firstRead := adderRecord_read (oracles := oracles) (services := services)
    layout.adderLayout wide physical sameWires offset output observed outputSafe
    before.1 outcomes.2.1
  have beforeRead := comparisonRecord_read (oracles := oracles) (services := services)
    layout wide physical sameWires scratch.thresholdRead scratch observed wordSafe flagSafe store
  exact lastRead.trans (secondRead.trans (firstRead.trans beforeRead))

/-- The actual full runtime code preserves every original read outside its supplied write ports. -/
lemma codeRecord_read {shape : CShape} (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (observed : CInputRef ctx shape)
    (thresholdSafe : scratch.threshold.key ∉ observed.storageKeys)
    (wordSafe : scratch.negative.key ∉ observed.storageKeys)
    (flagSafe : scratch.isZero.key ∉ observed.storageKeys)
    (outputSafe : ∀ index, (output index).key ∉ observed.storageKeys) (store : Store ctx)
    (outcomes : CodeOutcomes layout physical sameWires) :
    (codeRecord (oracles := oracles) (services := services)
      layout wide physical sameWires modulus offset scratch output store outcomes).1.read observed =
        store.read observed := by
  rcases outcomes with ⟨ignored, selected⟩
  cases selected with
  | inl zero => exact testedStore_read modulus offset scratch observed wordSafe flagSafe store
  | inr running =>
      let current := bodyInput (oracles := oracles) (services := services)
        modulus offset scratch store
      have retained := bodyRecord_read (oracles := oracles) (services := services)
        layout wide physical sameWires offset scratch output observed wordSafe flagSafe outputSafe
        current running.2
      have prepared : current.read observed = store.read observed := by
        change ((testedStore modulus offset scratch store).applyOp
          (differenceOp modulus offset scratch)).read observed = _
        rw [Store.read_applyOp_of_not_mem_storageKeys _ _ _ thresholdSafe,
          testedStore_read modulus offset scratch observed wordSafe flagSafe]
      exact retained.trans prepared

/-- Every actual branch and both physical measurement tuples preserve the two original input words.
-/
lemma codeRecord_inputs (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : Separated modulus offset scratch output) (store : Store ctx)
    (outcomes : CodeOutcomes layout physical sameWires) :
    let actual := codeRecord (oracles := oracles) (services := services)
      layout wide physical sameWires modulus offset scratch output store outcomes
    actual.1.read modulus = store.read modulus ∧ actual.1.read offset = store.read offset :=
  ⟨codeRecord_read layout wide physical sameWires modulus offset scratch output modulus
      separate.threshold_modulus separate.negative_modulus separate.flag_modulus
      separate.output_modulus store outcomes,
    codeRecord_read layout wide physical sameWires modulus offset scratch output offset
      separate.threshold_source separate.negative_source separate.flag_source
      separate.output_source store outcomes⟩

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction
