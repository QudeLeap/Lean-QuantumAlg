/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Streaming.Agreement
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Tail.Execution
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Tail.Resources
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Records.Coherent

/-!
# Actual runtime controlled addition with explicit small structural widths

Width zero is a literal identity. Width one reads its sole stored arithmetic
bit and executes the original control/target CNOT or its stored empty arm.
Larger widths execute the real streaming prefix followed by the paid phase/
carry repair tail. The old width-at-least-two proof is only the internal
comparison bridge for that last branch. Record allocation and physical-bank
budgets remain obligations of a surrounding complete algorithm.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Adder

noncomputable section

open Execution EncodedBit
open scoped BigOperators

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

/-- The width-at-least-two constructor uses the actual prefix and actual repair tail. -/
def wideCode (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) :
    Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false :=
  (Streaming.code layout wide physical sameWires source output).seq
    (Tail.code layout physical sameWires source output)

/-- Structural width selects literal small words or the actual measured prefix and paid tail. -/
def code (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) :
    Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false :=
  if zero : width = 0 then
    Circuit.id (model := .quantum AlgorithmGate.model oracles operations services) ctx
  else if one : width = 1 then
    offsetBit layout physical sameWires source ⟨0, by omega⟩
  else (Streaming.code layout (by omega) physical sameWires source output).seq
    (Tail.code layout physical sameWires source output)

/-- The zero-width constructor executes no gate and does not read an outcome bank. -/
lemma code_zero (layout : Layout encoding 0) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord 0))
    (output : Fin (0 - 2) → CWriteRef ctx (.finite 2)) :
    code (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires source output =
        Circuit.id (model := .quantum AlgorithmGate.model oracles operations services) ctx := rfl

/-- The one-bit constructor reads the actual stored bit and retains both original native arms. -/
lemma code_one (layout : Layout encoding 1) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord 1))
    (output : Fin (1 - 2) → CWriteRef ctx (.finite 2)) :
    code (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires source output =
        offsetBit layout physical sameWires source ⟨0, by decide⟩ := rfl

/-- The wide internal comparison branch is the same real prefix followed by the same real tail. -/
lemma code_wide (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) :
    code (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires source output =
        (Streaming.code layout wide physical sameWires source output).seq
          (Tail.code layout physical sameWires source output) := by
  rw [code, dite_eq_right (by omega : width ≠ 0), dite_eq_right (by omega : width ≠ 1)]

/-- Zero records require no live output cell or positive-width premise. -/
def emptyRecordBank (ctx : RuntimeCtx .quantum) : RecordBank ctx 0 where
  output := Fin.elim0
  distinct := fun first => Fin.elim0 first


local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

/-- The actual prefix outcomes are followed by the deterministic tail's sole physical outcome. -/
abbrev WideOutcomes (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) : Type :=
  (Unit × Streaming.WordOutcomes layout physical sameWires (Streaming.word width)) × Unit

/-- Actual wide execution retains the original writes, both component paths and all tail reads. -/
def wideRecord (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (store : Store ctx)
    (outcomes : WideOutcomes layout physical sameWires) :
    Store ctx × (wideCode (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires source output).Path :=
  let before := Streaming.codeRecord layout wide physical sameWires source output store outcomes.1
  (before.1, (before.2, Tail.record layout physical sameWires source output before.1))

/-- The actual repair matrix reads the Store produced by the same physical prefix outcome. -/
def wideKraus (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (environment : oracles.Interpretation) (Reference : Register) (store : Store ctx)
    (outcomes : WideOutcomes layout physical sameWires) :
    HilbertOperator (ctx.register.prod Reference) :=
  let before := Streaming.codeRecord (oracles := oracles) (operations := operations)
    (services := services) layout wide physical sameWires source output store outcomes.1
  UnitaryOperator.prodTensor
      ((Tail.selectedNative layout physical sameWires source output before.1).matrix environment)
      (1 : UnitaryOperator Reference) *
    Streaming.codeKraus (operations := operations) (services := services)
      layout wide physical sameWires source output environment Reference store outcomes.1

/-- Complete actual wide execution retains every original Store, History and Reference block. -/
lemma wideCode_blocks (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) result :
    (((wideCode layout wide physical sameWires source output).execute
      environment Reference state).block result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History),
        ∑ outcomes : WideOutcomes layout physical sameWires,
          if Instrument.retainedRecord (wideRecord (oracles := oracles) (operations := operations)
              (services := services) layout wide physical sameWires source output)
              original outcomes = result then
            wideKraus (oracles := oracles) (operations := operations) (services := services)
                layout wide physical sameWires source output environment.quantum Reference
                original.1 outcomes * (state.block original).matrix *
              (wideKraus (oracles := oracles) (operations := operations) (services := services)
                layout wide physical sameWires source output environment.quantum Reference
                original.1 outcomes).conjTranspose
          else 0 := by
  have actual := Instrument.execute_sequenceRetainedBlocks
    (Streaming.code layout wide physical sameWires source output)
    (Tail.code layout physical sameWires source output)
    (Streaming.codeRecord layout wide physical sameWires source output)
    (fun store (_ : Unit) => (store, Tail.record layout physical sameWires source output store))
    (fun reference store outcomes => Streaming.codeKraus layout wide physical sameWires source
      output environment.quantum reference store outcomes)
    (fun reference store (_ : Unit) => UnitaryOperator.prodTensor
      ((Tail.selectedNative layout physical sameWires source output store).matrix
        environment.quantum) (1 : UnitaryOperator reference))
    environment
    (fun reference _ _ input selected => Streaming.code_blocks layout wide physical sameWires
      source output environment reference input selected)
    (fun reference _ _ input selected => Streaming.native_blocks
      (Tail.code layout physical sameWires source output)
      (fun store => (store, Tail.record layout physical sameWires source output store))
      (fun store => (Tail.selectedNative layout physical sameWires source output store).matrix
        environment.quantum)
      environment reference input
      (Tail.code_execute layout physical sameWires source output environment reference input)
      selected)
    Reference state result
  refine actual.trans ?_
  apply Finset.sum_congr rfl
  intro original _
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro second _
  rfl

/-- Both full stored phase passes and arithmetic arms contribute to the independent size bound. -/
lemma wideCode_size (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) :
    (wideCode (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires source output).size ≤ 140 * width + 17 := by
  have before := Streaming.code_size (oracles := oracles) (operations := operations)
    (services := services) layout wide physical sameWires source output
  have tail := Tail.code_size (oracles := oracles) (operations := operations)
    (services := services) layout physical sameWires source output
  change 1 + (Streaming.code layout wide physical sameWires source output).size +
    (Tail.code layout physical sameWires source output).size ≤ _
  omega

/-- Width zero has the complete identity equation, including its unique actual history entry. -/
lemma code_zero_execute (layout : Layout encoding 0) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord 0))
    (output : Fin (0 - 2) → CWriteRef ctx (.finite 2))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (code layout physical sameWires source output).execute environment Reference state =
      state.mapClassical (fun entry => (entry.1, (entry.2.1, (entry.2.2, ())))) := by
  exact (Circuit.execute_id_mapClassical (allowAllocation := false)
    (environment := environment) Reference state).trans
      (ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _)

/-- Width one executes the original CNOT selected by its actual stored bit on the full state. -/
lemma code_one_execute (layout : Layout encoding 1) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord 1))
    (output : Fin (1 - 2) → CWriteRef ctx (.finite 2))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (code layout physical sameWires source output).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (bitOperator physical sameWires source ⟨0, by decide⟩
          [offsetGate layout ⟨0, by decide⟩] [] environment.quantum entry.1)
          (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
            let result := bitRecord (oracles := oracles) (operations := operations)
              (services := services) physical sameWires source ⟨0, by decide⟩
                [offsetGate layout ⟨0, by decide⟩] [] entry.1
            (result.1, (entry.2.1, (entry.2.2, result.2)))) :=
  offsetBit_execute layout physical sameWires source ⟨0, by decide⟩ environment Reference state

/-- The complete structural-width constructor counts all stored syntax, also at widths zero/one. -/
lemma code_size (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) :
    (code (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires source output).size ≤ 140 * width + 17 := by
  by_cases zero : width = 0
  · subst width
    change 1 ≤ 17
    omega
  · by_cases one : width = 1
    · subst width
      rw [code_one, offsetBit_size]
      omega
    · rw [code_wide layout (by omega)]
      exact wideCode_size layout (by omega) physical sameWires source output


/-- A theorem-side source list joins exactly the original prefix and repair tail. -/
def originalWord (layout : Layout encoding width) (wide : 2 ≤ width) (constant : BitVec width) :
    List (Instruction encoding (width - 2)) :=
  Streaming.originalWord layout wide constant ++ Tail.originalWord layout constant

/-- The source comparison is the complete original measured adder, with unchanged gates. -/
lemma originalWord_eq (layout : Layout encoding width) (wide : 2 ≤ width)
    (constant : BitVec width) : originalWord layout wide constant =
      layout.adderWord wide constant := by
  rw [originalWord, Streaming.originalWord_eq, Tail.originalWord_eq,
    Layout.adderWord_eq_stream_tail]

/-- Actual prefix measurements plus deterministic tail entries form an original physical record. -/
def originalOutcomes (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (constant : BitVec width) (outcomes : WideOutcomes layout physical sameWires) :
    Instruction.WordOutcomes physical sameWires (originalWord layout wide constant) :=
  Instruction.appendOutcomes physical sameWires
    (Streaming.originalWord layout wide constant) (Tail.originalWord layout constant)
    (Streaming.codeOutcomesEquiv layout wide physical sameWires constant outcomes.1)
    (Tail.originalOutcomes layout physical sameWires constant)

/-- The original complete physical record and new execution preserve the identical full Store. -/
lemma wideRecord_store_agrees (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (store : Store ctx)
    (outcomes : WideOutcomes layout physical sameWires) :
    (wideRecord (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires source output store outcomes).1 =
      (Instruction.wordActualRecord (oracles := oracles) (operations := operations)
        (services := services) physical sameWires output
        (originalWord layout wide (storedWord source store)) store
        (originalOutcomes layout wide physical sameWires
          (storedWord source store) outcomes)).1 := by
  have joined := Instruction.wordActualRecord_append_store (oracles := oracles)
    (operations := operations) (services := services) physical sameWires output
    (Streaming.originalWord layout wide (storedWord source store))
    (Tail.originalWord layout (storedWord source store)) store
    (Streaming.codeOutcomesEquiv layout wide physical sameWires
      (storedWord source store) outcomes.1)
    (Tail.originalOutcomes layout physical sameWires (storedWord source store))
  have tail := Tail.originalOutcomes_store (oracles := oracles) (operations := operations)
    (services := services) layout physical sameWires output (storedWord source store)
    (Instruction.wordActualRecord (oracles := oracles) (operations := operations)
      (services := services) physical sameWires output
      (Streaming.originalWord layout wide (storedWord source store)) store
      (Streaming.codeOutcomesEquiv layout wide physical sameWires
        (storedWord source store) outcomes.1)).1
  exact (Streaming.codeRecord_store_agrees layout wide physical sameWires source output
    store outcomes.1).trans (joined.trans tail).symm

/-- Actual runtime source reads give the original full-adder operator for every physical outcome. -/
lemma wideKraus_agrees (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : ∀ index, (output index).key ∉ source.storageKeys)
    (environment : oracles.Interpretation) (Reference : Register) (store : Store ctx)
    (outcomes : WideOutcomes layout physical sameWires) :
    wideKraus (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires source output environment Reference store outcomes =
      Instruction.wordActualKraus (operations := operations) (services := services)
        physical sameWires output environment Reference
        (originalWord layout wide (storedWord source store)) store
        (originalOutcomes layout wide physical sameWires (storedWord source store) outcomes) := by
  let before := Streaming.codeRecord (oracles := oracles) (operations := operations)
    (services := services) layout wide physical sameWires source output store outcomes.1
  have read : storedWord source before.1 = storedWord source store := by
    unfold storedWord
    rw [Streaming.codeRecord_read layout wide physical sameWires source output separate]
  have tail : (UnitaryOperator.prodTensor
      ((Tail.selectedNative layout physical sameWires source output before.1).matrix environment)
      (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference)) =
        Instruction.wordActualKraus (operations := operations) (services := services)
          physical sameWires output environment Reference
          (Tail.originalWord layout (storedWord source store)) before.1
          (Tail.originalOutcomes layout physical sameWires (storedWord source store)) := by
    rw [← read]
    exact (Tail.originalOutcomes_kraus layout physical sameWires source output environment
      Reference before.1).symm
  have joined := Instruction.wordActualKraus_append (operations := operations)
    (services := services) physical sameWires output environment Reference
    (Streaming.originalWord layout wide (storedWord source store))
    (Tail.originalWord layout (storedWord source store)) store
    (Streaming.codeOutcomesEquiv layout wide physical sameWires
      (storedWord source store) outcomes.1)
    (Tail.originalOutcomes layout physical sameWires (storedWord source store))
  have sameStore := Streaming.codeRecord_store_agrees (oracles := oracles)
    (operations := operations) (services := services) layout wide physical sameWires source
      output store outcomes.1
  have tailAtOriginal := tail.trans (congrArg (fun middle : Store ctx =>
    Instruction.wordActualKraus (operations := operations) (services := services)
      physical sameWires output environment Reference
      (Tail.originalWord layout (storedWord source store)) middle
      (Tail.originalOutcomes layout physical sameWires (storedWord source store))) sameStore)
  have product := congrArg₂ (fun first second : HilbertOperator (ctx.register.prod Reference) =>
    first * second) tailAtOriginal
    (Streaming.codeKraus_agrees (oracles := oracles) (operations := operations)
      (services := services) layout wide physical sameWires source output separate
        environment Reference store outcomes.1)
  exact product.trans joined.symm

private lemma original_kraus_transport (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (environment : oracles.Interpretation) (Reference : Register)
    (first second : List (Instruction encoding (width - 2))) (same : first = second)
    (store : Store ctx) (outcomes : Instruction.WordOutcomes physical sameWires first) :
    Instruction.wordActualKraus (operations := operations) (services := services)
      physical sameWires output environment Reference second store
      (Eq.mp (congrArg (Instruction.WordOutcomes physical sameWires) same) outcomes) =
        Instruction.wordActualKraus (operations := operations) (services := services)
          physical sameWires output environment Reference first store outcomes := by
  cases same
  rfl

/-- The real record supplies the original helper-clean coherent law without a consistency input. -/
lemma wideKraus_coherent (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (bank : RecordBank ctx (width - 2))
    (separate : ∀ index, (bank.output index).key ∉ source.storageKeys)
    (environment : oracles.Interpretation) (store : Store ctx)
    (outcomes : WideOutcomes layout physical sameWires)
    {Reference : Register} {Index : Type} [Fintype Index]
    (state : Index → Data) (reference : Index → Reference.Index) (amplitude : Index → ℂ)
    (clean : ∀ index helper, (layout.clean helper).get (state index) = false) :
    (wideKraus (operations := operations) (services := services)
      layout wide physical sameWires source bank.output environment Reference store
        outcomes).applyVec
        (HilbertVector.reindex
          ((basisOfEqualWires physical.toQuantum ctx.quantumLayout sameWires).prodCongr
            (Equiv.refl Reference.Index))
          (∑ index, amplitude index •
            (NormalizedVector.ket (R := Register.prod physical.toQuantum.register Reference)
              (physical.basisEquiv.symm (encoding.encode (state index)), reference index)).vec)) =
      HilbertVector.reindex
        ((basisOfEqualWires physical.toQuantum ctx.quantumLayout sameWires).prodCongr
          (Equiv.refl Reference.Index))
        (∑ index, (amplitude index * NormalizedVector.invSqrt2 ^ (width - 2)) •
          (NormalizedVector.ket (R := Register.prod physical.toQuantum.register Reference)
            (physical.basisEquiv.symm (encoding.encode (Instruction.wordLabel
              (layout.adderWord wide (storedWord source store)) (state index))),
              reference index)).vec)
      := by
  rw [wideKraus_agrees layout wide physical sameWires source bank.output separate]
  have actual := layout.adderWord_actual_record_coherent (oracles := oracles)
    (operations := operations) (services := services) wide (storedWord source store)
    physical sameWires bank environment store
    (Eq.mp (congrArg (Instruction.WordOutcomes physical sameWires)
      (originalWord_eq layout wide (storedWord source store)))
      (originalOutcomes layout wide physical sameWires (storedWord source store) outcomes))
    state reference amplitude clean
  have sameMatrix := original_kraus_transport (operations := operations) (services := services)
    physical sameWires bank.output environment Reference
    (originalWord layout wide (storedWord source store))
    (layout.adderWord wide (storedWord source store))
    (originalWord_eq layout wide (storedWord source store)) store
    (originalOutcomes layout wide physical sameWires (storedWord source store) outcomes)
  let initial : HilbertVector (ctx.register.prod Reference) := HilbertVector.reindex
    ((basisOfEqualWires physical.toQuantum ctx.quantumLayout sameWires).prodCongr
      (Equiv.refl Reference.Index))
    (∑ index, amplitude index •
      (NormalizedVector.ket (R := Register.prod physical.toQuantum.register Reference)
        (physical.basisEquiv.symm (encoding.encode (state index)), reference index)).vec)
  exact (congrArg (fun operator : HilbertOperator (ctx.register.prod Reference) =>
    operator.applyVec initial) sameMatrix).symm.trans actual


private lemma original_append_resources (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (second : List (Instruction encoding (width - 2)))
    (secondOutcomes : Instruction.WordOutcomes physical sameWires second) :
    ∀ (first : List (Instruction encoding (width - 2))) (store : Store ctx)
      (firstOutcomes : Instruction.WordOutcomes physical sameWires first),
    let before := Instruction.wordActualRecord (oracles := oracles) (operations := operations)
      (services := services) physical sameWires output first store firstOutcomes
    let after := Instruction.wordActualRecord (oracles := oracles) (operations := operations)
      (services := services) physical sameWires output second before.1 secondOutcomes
    let combined := Instruction.wordActualRecord (oracles := oracles) (operations := operations)
      (services := services) physical sameWires output (first ++ second) store
        (Instruction.appendOutcomes physical sameWires first second firstOutcomes secondOutcomes)
    (Instruction.wordCircuit physical sameWires output (first ++ second)).eventTrace combined.2 =
        (Instruction.wordCircuit physical sameWires output first).eventTrace before.2 ++
          (Instruction.wordCircuit physical sameWires output second).eventTrace after.2 ∧
      ∀ duration, (Instruction.wordCircuit physical sameWires output (first ++ second)).depth
          duration combined.2 =
        (Instruction.wordCircuit physical sameWires output first).depth duration before.2 +
          (Instruction.wordCircuit physical sameWires output second).depth duration after.2 := by
  intro first
  induction first with
  | nil => intro store outcomes; exact ⟨rfl, fun _ => (Nat.zero_add _).symm⟩
  | cons instruction rest ih =>
      intro store outcomes
      let current := instruction.circuit (oracles := oracles) (operations := operations)
        (services := services) physical sameWires output
      let actual := instruction.actualRecord (oracles := oracles) (operations := operations)
        (services := services) physical sameWires output store outcomes.1
      have later := ih actual.1 outcomes.2
      dsimp only at later ⊢
      constructor
      · exact (congrArg (fun traces => current.eventTrace actual.2 ++ traces) later.1).trans
          (List.append_assoc _ _ _).symm
      · intro duration
        exact (congrArg (fun time => current.depth duration actual.2 + time)
          (later.2 duration)).trans (Nat.add_assoc _ _ _).symm

/-- Event order and arbitrary-duration depth equal the complete original adder on one real path. -/
lemma wideCode_resources_agree (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : ∀ index, (output index).key ∉ source.storageKeys) (store : Store ctx)
    (outcomes : WideOutcomes layout physical sameWires) :
    let current := wideCode (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires source output
    let actual := wideRecord layout wide physical sameWires source output store outcomes
    let original := originalWord layout wide (storedWord source store)
    let old := Instruction.wordActualRecord (oracles := oracles) (operations := operations)
      (services := services) physical sameWires output original store
      (originalOutcomes layout wide physical sameWires (storedWord source store) outcomes)
    current.eventTrace actual.2 =
        (Instruction.wordCircuit physical sameWires output original).eventTrace old.2 ∧
      ∀ duration, current.depth duration actual.2 =
        (Instruction.wordCircuit physical sameWires output original).depth duration old.2 := by
  let before := Streaming.codeRecord (oracles := oracles) (operations := operations)
    (services := services) layout wide physical sameWires source output store outcomes.1
  have read : storedWord source before.1 = storedWord source store := by
    unfold storedWord
    rw [Streaming.codeRecord_read layout wide physical sameWires source output separate]
  have first := Streaming.code_resources_agree (oracles := oracles) (operations := operations)
    (services := services) layout wide physical sameWires source output separate store outcomes.1
  have lastTrace := Tail.code_events_agree (oracles := oracles) (operations := operations)
    (services := services) layout physical sameWires source output before.1
  have lastDepth := Tail.code_depth_agree (oracles := oracles) (operations := operations)
    (services := services) layout physical sameWires source output before.1
  rw [read] at lastTrace
  have joined := original_append_resources (oracles := oracles) (operations := operations)
    (services := services) physical sameWires output
    (Tail.originalWord layout (storedWord source store))
    (Tail.originalOutcomes layout physical sameWires (storedWord source store))
    (Streaming.originalWord layout wide (storedWord source store)) store
    (Streaming.codeOutcomesEquiv layout wide physical sameWires
      (storedWord source store) outcomes.1)
  dsimp only at first joined ⊢
  have sameStore := Streaming.codeRecord_store_agrees (oracles := oracles)
    (operations := operations) (services := services) layout wide physical sameWires source output
      store outcomes.1
  constructor
  · change (Streaming.code layout wide physical sameWires source output).eventTrace before.2 ++
      (Tail.code layout physical sameWires source output).eventTrace
        (Tail.record layout physical sameWires source output before.1) = _
    rw [first.1, lastTrace, sameStore]
    exact joined.1.symm
  · intro duration
    change (Streaming.code layout wide physical sameWires source output).depth duration before.2 +
      (Tail.code layout physical sameWires source output).depth duration
        (Tail.record layout physical sameWires source output before.1) = _
    have selected := lastDepth duration
    rw [read] at selected
    have sameTail := selected.trans (congrArg (fun middle : Store ctx =>
      (Instruction.wordCircuit (oracles := oracles) (operations := operations)
        (services := services) physical sameWires output
        (Tail.originalWord layout (storedWord source store))).depth duration
        (Instruction.wordActualRecord (oracles := oracles) (operations := operations)
          (services := services) physical sameWires output
          (Tail.originalWord layout (storedWord source store)) middle
          (Tail.originalOutcomes layout physical sameWires (storedWord source store))).2) sameStore)
    exact (congrArg₂ Nat.add (first.2 duration) sameTail).trans (joined.2 duration).symm

/-- No structural-width branch allocates quantum systems or additional classical storage. -/
lemma code_spaces (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (path : (code (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires source output).Path) :
    (code layout physical sameWires source output).peakResidentSpace path = ctx.residentSpace ∧
      (code layout physical sameWires source output).peakAuxiliarySpace path = ctx.auxiliarySpace :=
  ⟨Circuit.fixed_peakResidentSpace _ _, Circuit.fixed_peakAuxiliarySpace _ _⟩


/-- The real width-zero path has no native event. -/
lemma code_zero_events (layout : Layout encoding 0) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord 0))
    (output : Fin (0 - 2) → CWriteRef ctx (.finite 2))
    (path : (code (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires source output).Path) :
    (code layout physical sameWires source output).eventTrace path = [] := rfl

/-- Either stored width-one arm pays at most its single original CNOT event. -/
lemma code_one_eventCount (layout : Layout encoding 1) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord 1))
    (output : Fin (1 - 2) → CWriteRef ctx (.finite 2))
    (path : (code (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires source output).Path) :
    ((code layout physical sameWires source output).eventTrace path).length ≤ 1 :=
  Streaming.bit_count physical sameWires source ⟨0, by decide⟩
    [offsetGate layout ⟨0, by decide⟩] [] 1 (by change 1 ≤ 1; omega) (by change 0 ≤ 1; omega) path

/-- The same actual one-bit path has at most one unit-duration quantum step. -/
lemma code_one_depth (layout : Layout encoding 1) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord 1))
    (output : Fin (1 - 2) → CWriteRef ctx (.finite 2))
    (path : (code (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires source output).Path) :
    (code layout physical sameWires source output).depth (fun _ => 1) path ≤ 1 := by
  have counted := Circuit.depth_le_weightedCount_of_pool_le
    (code layout physical sameWires source output) (fun _ => 1) _ path le_rfl
  have bounded : (code layout physical sameWires source output).depth (fun _ => 1) path ≤
      ((code layout physical sameWires source output).eventTrace path).length := by
    simpa [Circuit.resourcePool, ResourcePool.weightedCount_ofList] using counted
  exact bounded.trans (code_one_eventCount layout physical sameWires source output path)

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Adder
