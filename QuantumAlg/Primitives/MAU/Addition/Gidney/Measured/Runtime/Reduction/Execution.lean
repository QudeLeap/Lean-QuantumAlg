/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Program

/-!
# Complete chronological records of the actual modular row

Each comparison retains its paid scratch writes. Both actual measured adders
retain their distinct outcomes even when they overwrite the same record bank.
All operators below describe the existing program on its actual intermediate
Store. They are not parameters or certificates supplied to its constructor.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction

noncomputable section

open Execution EncodedBit ClassicalRoutines.CounterDispatch
open scoped BigOperators

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}

private abbrev Model : ExecutionModel :=
  .quantum AlgorithmGate.model oracles BitWord.model services

/-- The complete comparison path includes its actual three paid writes and chosen native arm. -/
def comparisonRecord (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (store : Store ctx) : Store ctx ×
      (Comparison.complete (oracles := oracles) (services := services)
        layout wide physical sameWires source scratch.negative scratch.isZero).Path :=
  let before := Comparison.prepareRecord (oracles := oracles) (services := services)
    source scratch.negative scratch.isZero store
  let chosen := Classical.choose (Comparison.code_record_resources
    (oracles := oracles) (operations := BitWord.model) (services := services)
    layout wide physical sameWires scratch.negativeRead scratch.zeroRead)
  (before.1, (before.2, chosen before.1))

/-- The native operator is selected from the same actual Store after preparation. -/
def comparisonWord (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (source : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (store : Store ctx) : List (GateSpec encoding) :=
  let before := Comparison.prepareRecord (oracles := oracles) (services := services)
    source scratch.negative scratch.isZero store
  if (before.1.read scratch.zeroRead).toBool then []
  else Comparison.activeWord layout wide (storedWord scratch.negativeRead before.1)

/-- Actual comparison execution retains every overwritten Store fiber and reference correlation. -/
lemma comparison_execute (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (environment : (Model (oracles := oracles) (services := services)).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (Comparison.complete layout wide physical sameWires source
        scratch.negative scratch.isZero).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((native physical sameWires (comparisonWord (oracles := oracles) (services := services)
          layout wide source scratch entry.1)).matrix environment.quantum)
        (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
          let result := comparisonRecord (oracles := oracles) (services := services)
            layout wide physical sameWires source scratch entry.1
          (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  have actual := Classical.choose_spec (Comparison.code_record_resources
    (oracles := oracles) (operations := BitWord.model) (services := services)
    layout wide physical sameWires scratch.negativeRead scratch.zeroRead)
  refine (Circuit.execute_seq (environment := environment) (Reference := Reference)
    (Comparison.prepare (oracles := oracles) (services := services)
      source scratch.negative scratch.isZero)
    (Comparison.code (oracles := oracles) (operations := BitWord.model) (services := services)
      layout wide physical sameWires scratch.negativeRead scratch.zeroRead) state).trans ?_
  rw [Comparison.prepare_execute, actual.execution environment]
  simp only [ExecutionState.applyUnitary_mapClassical, State.mapHistory,
    ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

private def Blocks {Outcome : Type} [Fintype Outcome]
    (program : Circuit (Model (oracles := oracles) (services := services)) ctx ctx false)
    (record : Store ctx → Outcome → Store ctx × program.Path)
    (operator : (Reference : Register) → Store ctx → Outcome →
      HilbertOperator (ctx.register.prod Reference))
    (environment : (Model (oracles := oracles) (services := services)).Environment) : Prop :=
  ∀ (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) result,
    ((program.execute environment Reference state).block result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History), ∑ outcome : Outcome,
        if Instrument.retainedRecord record original outcome = result then
          operator Reference original.1 outcome * (state.block original).matrix *
            (operator Reference original.1 outcome).conjTranspose else 0

private lemma sequence_blocks {First Second : Type} [Fintype First] [Fintype Second]
    (first second : Circuit (Model (oracles := oracles) (services := services)) ctx ctx false)
    (firstRecord : Store ctx → First → Store ctx × first.Path)
    (secondRecord : Store ctx → Second → Store ctx × second.Path)
    (firstOperator : (Reference : Register) → Store ctx → First →
      HilbertOperator (ctx.register.prod Reference))
    (secondOperator : (Reference : Register) → Store ctx → Second →
      HilbertOperator (ctx.register.prod Reference))
    (environment : (Model (oracles := oracles) (services := services)).Environment)
    (head : Blocks first firstRecord firstOperator environment)
    (tail : Blocks second secondRecord secondOperator environment) :
    Blocks (first.seq second)
      (fun store (outcomes : First × Second) => Instrument.sequenceRetainedRecord
        first second firstRecord secondRecord store outcomes.1 outcomes.2)
      (fun reference store outcomes =>
        secondOperator reference (firstRecord store outcomes.1).1 outcomes.2 *
          firstOperator reference store outcomes.1) environment := by
  intro reference history _ state result
  have actual := Instrument.execute_sequenceRetainedBlocks first second firstRecord secondRecord
    firstOperator secondOperator environment head tail reference state result
  refine actual.trans ?_
  apply Finset.sum_congr rfl
  intro original _
  rw [Fintype.sum_prod_type]

private lemma comparison_blocks (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (environment : (Model (oracles := oracles) (services := services)).Environment) :
    Blocks (Comparison.complete layout wide physical sameWires source
      scratch.negative scratch.isZero)
      (fun store (_ : Unit) => comparisonRecord (oracles := oracles) (services := services)
        layout wide physical sameWires source scratch store)
      (fun reference store (_ : Unit) => UnitaryOperator.prodTensor
        ((native physical sameWires (comparisonWord (oracles := oracles) (services := services)
          layout wide source scratch store)).matrix environment.quantum)
        (1 : UnitaryOperator reference)) environment := by
  intro reference history _ state result
  exact Streaming.native_blocks
    (Comparison.complete layout wide physical sameWires source scratch.negative scratch.isZero)
    (comparisonRecord (oracles := oracles) (services := services)
      layout wide physical sameWires source scratch)
    (fun store => (native physical sameWires
      (comparisonWord (oracles := oracles) (services := services)
        layout wide source scratch store)).matrix environment.quantum)
    environment reference state
    (comparison_execute layout wide physical sameWires source scratch environment reference state)
    result

private lemma toggle_blocks (layout : Measured.Reduction.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (environment : (Model (oracles := oracles) (services := services)).Environment) :
    Blocks (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
      (allowAllocation := false)
      (native (oracles := oracles) physical sameWires layout.toggleFlagGates))
      (fun store (_ : Unit) => (store, ()))
      (fun reference _ (_ : Unit) => UnitaryOperator.prodTensor
        ((native physical sameWires layout.toggleFlagGates).matrix environment.quantum)
        (1 : UnitaryOperator reference)) environment := by
  intro reference history _ state result
  exact Streaming.native_blocks
    (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
      (allowAllocation := false)
      (native (oracles := oracles) physical sameWires layout.toggleFlagGates))
    (fun store => (store, ()))
    (fun _ => (native physical sameWires layout.toggleFlagGates).matrix environment.quantum)
    environment reference state
    ((Circuit.execute_unitary environment state
      (native physical sameWires layout.toggleFlagGates)).trans
        (ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _))
    result

/-- Two independent measured tuples remain separated by their actual comparison/toggle records. -/
abbrev BodyOutcomes (layout : Measured.Reduction.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) : Type :=
  Unit × (Adder.WideOutcomes layout.adderLayout physical sameWires ×
    (Unit × (Adder.WideOutcomes layout.adderLayout physical sameWires × Unit)))

/-- Both measured record-bank overwrites and all three native paths remain in execution order. -/
def bodyRecord (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (store : Store ctx)
    (outcomes : BodyOutcomes layout physical sameWires) : Store ctx ×
      (body (oracles := oracles) (services := services)
        layout wide physical sameWires offset scratch output).Path :=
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
  (last.1, (before.2, (first.2, ((), (second.2, last.2)))))

/-- The five operators read precisely the same actual chronological Stores as the full record. -/
def bodyKraus (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (environment : oracles.Interpretation) (Reference : Register) (store : Store ctx)
    (outcomes : BodyOutcomes layout physical sameWires) :
    HilbertOperator (ctx.register.prod Reference) :=
  let before := comparisonRecord (oracles := oracles) (services := services)
    layout wide physical sameWires scratch.thresholdRead scratch store
  let first := Adder.wideRecord (oracles := oracles) (operations := BitWord.model)
    (services := services) layout.adderLayout wide physical sameWires offset output
    before.1 outcomes.2.1
  let second := Adder.wideRecord (oracles := oracles) (operations := BitWord.model)
    (services := services) layout.adderLayout wide physical sameWires scratch.negativeRead output
    first.1 outcomes.2.2.2.1
  (UnitaryOperator.prodTensor
    ((native physical sameWires (comparisonWord (oracles := oracles) (services := services)
      layout wide offset scratch second.1)).matrix environment)
    (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference)) *
      Adder.wideKraus (operations := BitWord.model) (services := services)
        layout.adderLayout wide physical sameWires scratch.negativeRead output environment
        Reference first.1 outcomes.2.2.2.1 *
      (UnitaryOperator.prodTensor
        ((native physical sameWires layout.toggleFlagGates).matrix environment)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference)) *
      Adder.wideKraus (operations := BitWord.model) (services := services)
        layout.adderLayout wide physical sameWires offset output environment
        Reference before.1 outcomes.2.1 *
      (UnitaryOperator.prodTensor
        ((native physical sameWires (comparisonWord (oracles := oracles) (services := services)
          layout wide scratch.thresholdRead scratch store)).matrix environment)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))

/-- The same actual five-stage body has this full block sum on arbitrary correlated inputs. -/
lemma body_blocks (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (environment : (Model (oracles := oracles) (services := services)).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) result :
    (((body layout wide physical sameWires offset scratch output).execute
      environment Reference state).block result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History),
        ∑ outcomes : BodyOutcomes layout physical sameWires,
          if Instrument.retainedRecord (bodyRecord (oracles := oracles) (services := services)
              layout wide physical sameWires offset scratch output) original outcomes = result then
            bodyKraus (oracles := oracles) (services := services) layout wide physical sameWires
                offset scratch output environment.quantum Reference original.1 outcomes *
              (state.block original).matrix *
                (bodyKraus (oracles := oracles) (services := services)
                  layout wide physical sameWires offset scratch output environment.quantum
                  Reference original.1 outcomes).conjTranspose else 0 := by
  have last := comparison_blocks layout wide physical sameWires offset scratch environment
  have second : Blocks
      (Adder.wideCode (oracles := oracles) (operations := BitWord.model) (services := services)
        layout.adderLayout wide physical sameWires scratch.negativeRead output)
      (Adder.wideRecord (oracles := oracles) (operations := BitWord.model) (services := services)
        layout.adderLayout wide physical sameWires scratch.negativeRead output)
      (fun reference store outcome => Adder.wideKraus (operations := BitWord.model)
        (services := services) layout.adderLayout wide physical sameWires scratch.negativeRead
          output environment.quantum reference store outcome) environment := by
    intro reference history _ input selected
    exact Adder.wideCode_blocks layout.adderLayout wide physical sameWires
      scratch.negativeRead output environment reference input selected
  have tail := sequence_blocks _ _ _ _ _ _ environment second last
  have middle := sequence_blocks _ _ _ _ _ _ environment
    (toggle_blocks layout physical sameWires environment) tail
  have first : Blocks
      (Adder.wideCode (oracles := oracles) (operations := BitWord.model) (services := services)
        layout.adderLayout wide physical sameWires offset output)
      (Adder.wideRecord (oracles := oracles) (operations := BitWord.model) (services := services)
        layout.adderLayout wide physical sameWires offset output)
      (fun reference store outcome => Adder.wideKraus (operations := BitWord.model)
        (services := services) layout.adderLayout wide physical sameWires offset output
          environment.quantum reference store outcome) environment := by
    intro reference history _ input selected
    exact Adder.wideCode_blocks layout.adderLayout wide physical sameWires offset output
      environment reference input selected
  have afterFirst := sequence_blocks _ _ _ _ _ _ environment first middle
  have all := sequence_blocks _ _ _ _ _ _ environment
    (comparison_blocks layout wide physical sameWires scratch.thresholdRead scratch environment)
    afterFirst
  exact all Reference state result

private lemma classical_blocks
    (program : Circuit (Model (oracles := oracles) (services := services)) ctx ctx false)
    (record : Store ctx → Store ctx × program.Path)
    (environment : (Model (oracles := oracles) (services := services)).Environment)
    (equation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      program.execute environment Reference state = state.mapClassical (fun entry =>
        let result := record entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2))))) :
    Blocks program (fun store (_ : Unit) => record store) (fun _ _ _ => 1) environment := by
  intro reference history _ state result
  rw [equation]
  have actual := ExecutionState.mapClassical_block_matrix state
    (fun entry => ((record entry.1).1, (entry.2.1, (entry.2.2, (record entry.1).2)))) result
  refine actual.trans ?_
  apply Finset.sum_congr rfl
  intro original _
  simp only [Fintype.sum_unique, Matrix.conjTranspose_one, one_mul, mul_one]
  rfl

/-- The active arm retains the paid difference instruction before both measured outcomes. -/
def activeRecord (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (store : Store ctx)
    (outcomes : Unit × BodyOutcomes layout physical sameWires) : Store ctx ×
      (active (oracles := oracles) (services := services)
        layout wide physical sameWires modulus offset scratch output).Path :=
  let before := Native.step (model := Model (oracles := oracles) (services := services))
    (allowAllocation := false) (differenceOp modulus offset scratch) store
  let after := bodyRecord (oracles := oracles) (services := services)
    layout wide physical sameWires offset scratch output before.1 outcomes.2
  (after.1, (before.2, after.2))

/-- The active arm's quantum operator reads the Store returned by the actual difference write. -/
def activeKraus (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (environment : oracles.Interpretation) (Reference : Register) (store : Store ctx)
    (outcomes : Unit × BodyOutcomes layout physical sameWires) :
    HilbertOperator (ctx.register.prod Reference) :=
  bodyKraus (oracles := oracles) (services := services)
    layout wide physical sameWires offset scratch output environment Reference
    (Native.step (model := Model (oracles := oracles) (services := services))
      (allowAllocation := false) (differenceOp modulus offset scratch) store).1 outcomes.2

/-- The paid subtraction and both full measured histories occur in the same actual active run. -/
lemma active_blocks (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (environment : (Model (oracles := oracles) (services := services)).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) result :
    (((active layout wide physical sameWires modulus offset scratch output).execute
      environment Reference state).block result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History),
        ∑ outcomes : Unit × BodyOutcomes layout physical sameWires,
          if Instrument.retainedRecord (activeRecord (oracles := oracles) (services := services)
              layout wide physical sameWires modulus offset scratch output)
              original outcomes = result then
            activeKraus (oracles := oracles) (services := services) layout wide physical sameWires
                modulus offset scratch output environment.quantum Reference original.1 outcomes *
              (state.block original).matrix *
                (activeKraus (oracles := oracles) (services := services)
                  layout wide physical sameWires modulus offset scratch output environment.quantum
                  Reference original.1 outcomes).conjTranspose else 0 := by
  have first := classical_blocks
    (Native.leaf (model := Model (oracles := oracles) (services := services))
      (allowAllocation := false) (differenceOp modulus offset scratch))
    (Native.step (model := Model (oracles := oracles) (services := services))
      (allowAllocation := false) (differenceOp modulus offset scratch)) environment
    (fun reference _ _ input => Native.leaf_execute
      (model := Model (oracles := oracles) (services := services)) (allowAllocation := false)
      (differenceOp modulus offset scratch) environment reference input)
  have last : Blocks (body layout wide physical sameWires offset scratch output)
      (bodyRecord (oracles := oracles) (services := services)
        layout wide physical sameWires offset scratch output)
      (fun reference store outcomes => bodyKraus (oracles := oracles) (services := services)
        layout wide physical sameWires offset scratch output environment.quantum reference
        store outcomes) environment := by
    intro reference history _ input selected
    exact body_blocks layout wide physical sameWires offset scratch output
      environment reference input selected
  have joined := sequence_blocks _ _ _ _ _ _ environment first last
  have actual := joined Reference state result
  refine actual.trans ?_
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro outcomes _
  change (if Instrument.retainedRecord
      (activeRecord (oracles := oracles) (services := services)
        layout wide physical sameWires modulus offset scratch output)
        original outcomes = result then
    (activeKraus (oracles := oracles) (services := services) layout wide physical sameWires
      modulus offset scratch output environment.quantum Reference original.1 outcomes * 1) *
        (state.block original).matrix *
        Matrix.conjTranspose (activeKraus (oracles := oracles) (services := services)
          layout wide physical sameWires modulus offset scratch output environment.quantum
          Reference original.1 outcomes * 1) else 0) = _
  simp only [mul_one]

private lemma tagged_blocks {Outcome TaggedPath : Type} [Fintype Outcome] [Fintype TaggedPath]
    (program : Circuit (Model (oracles := oracles) (services := services)) ctx ctx false)
    (record : Store ctx → Outcome → Store ctx × program.Path)
    (operator : (Reference : Register) → Store ctx → Outcome →
      HilbertOperator (ctx.register.prod Reference))
    (environment : (Model (oracles := oracles) (services := services)).Environment)
    (actual : Blocks program record operator environment) (tag : program.Path → TaggedPath)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) result :
    (((program.execute environment Reference state).mapHistory
      (fun history => (history.1, (history.2.1, tag history.2.2)))).block result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History), ∑ outcome : Outcome,
        if Instrument.retainedRecord
            (fun store selected => ((record store selected).1, tag (record store selected).2))
            original outcome = result then
          operator Reference original.1 outcome * (state.block original).matrix *
            (operator Reference original.1 outcome).conjTranspose else 0 := by
  have mapped := Instrument.mapClassical_retained_matrix
    (program.execute environment Reference state)
    (Instrument.retainedRecord record)
    (fun original outcome => operator Reference original.1 outcome * (state.block original).matrix *
      (operator Reference original.1 outcome).conjTranspose)
    (actual Reference state)
    (fun entry => (entry.1, (entry.2.1, (entry.2.2.1, tag entry.2.2.2)))) result
  have same : (program.execute environment Reference state).mapHistory
      (fun history => (history.1, (history.2.1, tag history.2.2))) =
      (program.execute environment Reference state).mapClassical
        (fun entry => (entry.1, (entry.2.1, (entry.2.2.1, tag entry.2.2.2)))) :=
    ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _
  refine (congrArg (fun current : State ctx Reference
    (services.HiddenState × (History × TaggedPath)) => (current.block result).matrix) same).trans
      (mapped.trans ?_)
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro outcome _
  rfl

private def conditionalRecord {First Second : Type}
    (input : CInputRef ctx .bit)
    (whenTrue whenFalse : Circuit (Model (oracles := oracles) (services := services)) ctx ctx false)
    (firstRecord : Store ctx → First → Store ctx × whenTrue.Path)
    (secondRecord : Store ctx → Second → Store ctx × whenFalse.Path) :
    Store ctx → First ⊕ Second → Store ctx × (Circuit.ifBit input whenTrue whenFalse).Path
  | store, .inl outcome => ((firstRecord store outcome).1, .inl (firstRecord store outcome).2)
  | store, .inr outcome => ((secondRecord store outcome).1, .inr (secondRecord store outcome).2)

private def conditionalKraus {First Second : Type}
    (input : CInputRef ctx .bit)
    (firstOperator : (Reference : Register) → Store ctx → First →
      HilbertOperator (ctx.register.prod Reference))
    (secondOperator : (Reference : Register) → Store ctx → Second →
      HilbertOperator (ctx.register.prod Reference))
    (Reference : Register) (store : Store ctx) : First ⊕ Second →
      HilbertOperator (ctx.register.prod Reference)
  | .inl outcome => if (store.read input).toBool then firstOperator Reference store outcome else 0
  | .inr outcome => if (store.read input).toBool then 0 else secondOperator Reference store outcome

private lemma conditional_blocks {First Second : Type} [Fintype First] [Fintype Second]
    (input : CInputRef ctx .bit)
    (whenTrue whenFalse : Circuit (Model (oracles := oracles) (services := services)) ctx ctx false)
    (firstRecord : Store ctx → First → Store ctx × whenTrue.Path)
    (secondRecord : Store ctx → Second → Store ctx × whenFalse.Path)
    (firstOperator : (Reference : Register) → Store ctx → First →
      HilbertOperator (ctx.register.prod Reference))
    (secondOperator : (Reference : Register) → Store ctx → Second →
      HilbertOperator (ctx.register.prod Reference))
    (environment : (Model (oracles := oracles) (services := services)).Environment)
    (firstActual : Blocks whenTrue firstRecord firstOperator environment)
    (secondActual : Blocks whenFalse secondRecord secondOperator environment) :
    Blocks (Circuit.ifBit input whenTrue whenFalse)
      (conditionalRecord input whenTrue whenFalse firstRecord secondRecord)
      (conditionalKraus input firstOperator secondOperator) environment := by
  intro reference history _ state result
  rw [Circuit.execute_ifBit_classical_block]
  simp only [Fintype.sum_bool, Circuit.conditionalClassicalPart]
  rw [tagged_blocks whenTrue firstRecord firstOperator environment firstActual Sum.inl,
    tagged_blocks whenFalse secondRecord secondOperator environment secondActual Sum.inr,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro original _
  rw [Fintype.sum_sum_type]
  apply congrArg₂ (fun left right : HilbertOperator (ctx.register.prod reference) => left + right)
  · apply Finset.sum_congr rfl
    intro outcome _
    dsimp only [Instrument.retainedRecord, conditionalRecord, conditionalKraus]
    cases chosen : (original.1.read input).toBool <;>
      simp [ExecutionState.selectClassical_block, chosen]
  · apply Finset.sum_congr rfl
    intro outcome _
    dsimp only [Instrument.retainedRecord, conditionalRecord, conditionalKraus]
    cases chosen : (original.1.read input).toBool <;>
      simp [ExecutionState.selectClassical_block, chosen]

/-- The test path precedes either a unique zero outcome or the complete active physical tuple. -/
abbrev CodeOutcomes (layout : Measured.Reduction.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) : Type :=
  Unit × (Unit ⊕ (Unit × BodyOutcomes layout physical sameWires))

/-- Complete actual output records retain both preparation writes and the tagged chosen arm. -/
def codeRecord (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (store : Store ctx)
    (outcomes : CodeOutcomes layout physical sameWires) : Store ctx ×
      (code (oracles := oracles) (services := services)
        layout wide physical sameWires modulus offset scratch output).Path :=
  let before := testRecord (oracles := oracles) (services := services) modulus offset scratch store
  let after := conditionalRecord scratch.zeroRead
    (Circuit.id (model := Model (oracles := oracles) (services := services)) ctx)
    (active (oracles := oracles) (services := services)
      layout wide physical sameWires modulus offset scratch output)
    (fun current (_ : Unit) => (current, ()))
    (activeRecord (oracles := oracles) (services := services)
      layout wide physical sameWires modulus offset scratch output) before.1 outcomes.2
  (after.1, (before.2, after.2))

/-- Inactive outcome families have zero operator; the actually read zero bit selects the real arm.
-/
def codeKraus (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (environment : oracles.Interpretation) (Reference : Register) (store : Store ctx)
    (outcomes : CodeOutcomes layout physical sameWires) :
    HilbertOperator (ctx.register.prod Reference) :=
  conditionalKraus scratch.zeroRead (fun _ _ (_ : Unit) => 1)
    (fun reference current chosen => activeKraus (oracles := oracles) (services := services)
      layout wide physical sameWires modulus offset scratch output environment reference
      current chosen) Reference
    (testRecord (oracles := oracles) (services := services) modulus offset scratch store).1
    outcomes.2

/-- The actual full program keeps every Store fiber, real branch, physical outcome and old history.
-/
lemma code_blocks (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (environment : (Model (oracles := oracles) (services := services)).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) result :
    (((code layout wide physical sameWires modulus offset scratch output).execute
      environment Reference state).block result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History),
        ∑ outcomes : CodeOutcomes layout physical sameWires,
          if Instrument.retainedRecord (codeRecord (oracles := oracles) (services := services)
              layout wide physical sameWires modulus offset scratch output)
              original outcomes = result then
            codeKraus (oracles := oracles) (services := services) layout wide physical sameWires
                modulus offset scratch output environment.quantum Reference original.1 outcomes *
              (state.block original).matrix *
                (codeKraus (oracles := oracles) (services := services)
                  layout wide physical sameWires modulus offset scratch output environment.quantum
                  Reference original.1 outcomes).conjTranspose else 0 := by
  have tested := classical_blocks (test modulus offset scratch)
    (testRecord (oracles := oracles) (services := services) modulus offset scratch) environment
    (fun reference _ _ input => test_execute modulus offset scratch environment reference input)
  have identity := classical_blocks
    (Circuit.id (model := Model (oracles := oracles) (services := services)) ctx)
    (fun current => (current, ())) environment (by
      intro reference history _ input
      rw [Circuit.execute_id_mapClassical]
      exact ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _)
  have running : Blocks (active layout wide physical sameWires modulus offset scratch output)
      (activeRecord (oracles := oracles) (services := services)
        layout wide physical sameWires modulus offset scratch output)
      (fun reference current chosen => activeKraus (oracles := oracles) (services := services)
        layout wide physical sameWires modulus offset scratch output environment.quantum reference
        current chosen) environment := by
    intro reference history _ input selected
    exact active_blocks layout wide physical sameWires modulus offset scratch output
      environment reference input selected
  have chosen := conditional_blocks scratch.zeroRead _ _ _ _ _ _ environment identity running
  have actual := sequence_blocks _ _ _ _ _ _ environment tested chosen Reference state result
  refine actual.trans ?_
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro outcomes _
  dsimp only [Instrument.retainedRecord, Instrument.sequenceRetainedRecord, codeRecord, codeKraus]
  simp only [mul_one]
  split_ifs <;> rfl

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction
