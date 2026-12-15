/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity.Program
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Scope.Execution
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Scope.Restoration
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Reduction.Stages.Second
import all QuantumAlg.Core.Execution.Instrument.Sequence

/-!
# Actual full-capacity records and complete reference-preserving blocks

The two paid flag gates surround the same measured adder. Its physical
outcomes, real record writes, full Store, hidden service state and incoming
History remain in the complete block sum. Structural word equality is used
only to identify that existing program, never to supply an arithmetic action.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity

noncomputable section

open Execution ClassicalWorkspace EncodedBit Instrument ClassicalRoutines.CounterDispatch
open scoped BigOperators

attribute [local instance] Classical.decEq

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}

namespace Dyadic

/-- The same actual wider program with its structural-width reduction made explicit. -/
def wideCode (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx false :=
  (toggle layout physical sameWires).seq
    ((Adder.wideCode layout.adderLayout wide physical sameWires offset output).seq
      (toggle layout physical sameWires))

/-- Both real unitary path entries enclose the same complete measured-adder tuple. -/
abbrev WideOutcomes (layout : Measured.Reduction.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) : Type :=
  Unit × (Adder.WideOutcomes layout.adderLayout physical sameWires × Unit)

/-- The actual measured Store and all three chronological paths are retained together. -/
def wideRecord (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (store : Store ctx)
    (outcomes : WideOutcomes layout physical sameWires) : Store ctx ×
      (wideCode (oracles := oracles) (services := services)
        layout wide physical sameWires offset output).Path :=
  let middle := Adder.wideRecord (oracles := oracles) (operations := BitWord.model)
    (services := services) layout.adderLayout wide physical sameWires offset output
    store outcomes.2.1
  (middle.1, ((), (middle.2, ())))

/-- The real paid flag matrices surround the actual measured adder beside the same reference. -/
def wideKraus (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (environment : oracles.Interpretation) (Reference : Register) (store : Store ctx)
    (outcomes : WideOutcomes layout physical sameWires) :
    HilbertOperator (ctx.register.prod Reference) :=
  let flag := UnitaryOperator.prodTensor
    ((native physical sameWires layout.toggleFlagGates).matrix environment)
    (1 : UnitaryOperator Reference)
  (flag : HilbertOperator (ctx.register.prod Reference)) *
    Adder.wideKraus (operations := BitWord.model) (services := services)
      layout.adderLayout wide physical sameWires offset output environment Reference
      store outcomes.2.1 * flag

/-- Complete arbitrary correlated input blocks follow this exact real three-stage execution. -/
lemma capacity_dyadic_wide_blocks (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) result :
    (((wideCode layout wide physical sameWires offset output).execute
      environment Reference state).block result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History),
        ∑ outcomes : WideOutcomes layout physical sameWires,
          if Instrument.retainedRecord (wideRecord (oracles := oracles) (services := services)
              layout wide physical sameWires offset output) original outcomes = result then
            wideKraus (services := services) layout wide physical sameWires offset output
                environment.quantum Reference original.1 outcomes *
              (state.block original).matrix *
                (wideKraus (services := services) layout wide physical sameWires offset output
                  environment.quantum Reference original.1 outcomes).conjTranspose else 0 := by
  have middle : Reduction.Blocks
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
  have last := Reduction.toggle_blocks layout physical sameWires environment
  have tail := Reduction.sequence_blocks _ _ _ _ _ _ environment middle last
  have complete := Reduction.sequence_blocks _ _ _ _ _ _ environment last tail
  exact complete Reference state result

/-- The theorem-side word retains the original common scalar on every clean-helper family. -/
lemma capacity_dyadic_original_coherent (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (constant : BitVec width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (bank : RecordBank ctx (width - 2)) (environment : oracles.Interpretation) :
    Instruction.RecordCoherent (operations := BitWord.model) (services := services)
      physical sameWires bank.output environment (originalWord layout wide constant)
        (NormalizedVector.invSqrt2 ^ (width - 2)) layout.helpersClean := by
  have first := Instruction.recordCoherent_native (operations := BitWord.model)
    (services := services) physical sameWires bank.output environment layout.toggleFlagGates
    layout.helpersClean
  have middle := Measured.Reduction.Layout.reductionAdder_recordCoherent
    (operations := BitWord.model) (services := services) layout wide constant
    physical sameWires bank environment
  have firstFrame := Measured.Reduction.Layout.toggle_preserves_helpers layout
  have middleFrame := Measured.Reduction.Layout.adder_preserves_helpers layout wide constant
  have pair := Instruction.recordCoherent_append physical sameWires bank.output environment
    [.native layout.toggleFlagGates] (layout.adderLayout.adderWord wide constant)
    1 (NormalizedVector.invSqrt2 ^ (width - 2)) layout.helpersClean layout.helpersClean
    first middle firstFrame
  have preserved := Instruction.wordLabel_preserves_append layout.helpersClean
    [.native layout.toggleFlagGates] (layout.adderLayout.adderWord wide constant)
    firstFrame middleFrame
  have complete := Instruction.recordCoherent_append physical sameWires bank.output environment
    ([.native layout.toggleFlagGates] ++ layout.adderLayout.adderWord wide constant)
    [.native layout.toggleFlagGates] (1 * NormalizedVector.invSqrt2 ^ (width - 2)) 1
    layout.helpersClean layout.helpersClean pair first preserved
  simpa only [originalWord, one_mul, mul_one] using complete

/-- The same measured tuple supplies the original word's complete physical outcome tuple. -/
def originalWideOutcomes (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (constant : BitVec width) (outcomes : WideOutcomes layout physical sameWires) :
    Instruction.WordOutcomes physical sameWires (originalWord layout wide constant) :=
  let middle := Eq.mp
    (congrArg (Instruction.WordOutcomes physical sameWires)
      (Adder.originalWord_eq layout.adderLayout wide constant))
    (Adder.originalOutcomes layout.adderLayout wide physical sameWires constant outcomes.2.1)
  Instruction.appendOutcomes physical sameWires
    ([.native layout.toggleFlagGates] ++ layout.adderLayout.adderWord wide constant)
    [.native layout.toggleFlagGates]
    (Instruction.appendOutcomes physical sameWires [.native layout.toggleFlagGates]
      (layout.adderLayout.adderWord wide constant) ((), ()) middle) ((), ())

/-- The actual full-capacity operator equals the original word on that same physical tuple. -/
lemma capacity_dyadic_wide_agrees (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : ∀ index, (output index).key ∉ offset.storageKeys)
    (environment : oracles.Interpretation) (Reference : Register) (store : Store ctx)
    (outcomes : WideOutcomes layout physical sameWires) :
    wideKraus (services := services) layout wide physical sameWires offset output
        environment Reference store outcomes =
      Instruction.wordActualKraus (operations := BitWord.model) (services := services)
        physical sameWires output environment Reference
        (originalWord layout wide (storedWord offset store)) store
        (originalWideOutcomes layout wide physical sameWires
          (storedWord offset store) outcomes) := by
  have transported := Adder.original_kraus_transport (operations := BitWord.model)
    (services := services) physical sameWires output environment Reference
    (Adder.originalWord layout.adderLayout wide (storedWord offset store))
    (layout.adderLayout.adderWord wide (storedWord offset store))
    (Adder.originalWord_eq layout.adderLayout wide (storedWord offset store)) store
    (Adder.originalOutcomes layout.adderLayout wide physical sameWires
      (storedWord offset store) outcomes.2.1)
  have middle := (Adder.wideKraus_agrees (operations := BitWord.model) (services := services)
    layout.adderLayout wide physical sameWires offset output separate
    environment Reference store outcomes.2.1).trans transported.symm
  let original := layout.adderLayout.adderWord wide (storedWord offset store)
  let selected : Instruction.WordOutcomes physical sameWires original :=
    Eq.mp (congrArg (Instruction.WordOutcomes physical sameWires)
      (Adder.originalWord_eq layout.adderLayout wide (storedWord offset store)))
      (Adder.originalOutcomes layout.adderLayout wide physical sameWires
        (storedWord offset store) outcomes.2.1)
  let fixed : Instruction.WordOutcomes physical sameWires
      (records := width - 2) [.native layout.toggleFlagGates] := ((), ())
  let joined := Instruction.appendOutcomes physical sameWires
    [.native layout.toggleFlagGates] original fixed selected
  let flag : HilbertOperator (ctx.register.prod Reference) := UnitaryOperator.prodTensor
    ((native physical sameWires layout.toggleFlagGates).matrix environment)
    (1 : UnitaryOperator Reference)
  let middleOperator := Instruction.wordActualKraus (operations := BitWord.model)
    (services := services) physical sameWires output environment Reference original store selected
  let prefixOperator := Instruction.wordActualKraus (operations := BitWord.model)
    (services := services) physical sameWires output environment Reference
    ([.native layout.toggleFlagGates] ++ original) store joined
  have first := Instruction.wordActualKraus_append (operations := BitWord.model)
    (services := services) physical sameWires output environment Reference
    [.native layout.toggleFlagGates] original store fixed selected
  have firstExact : prefixOperator = middleOperator * flag := by
    simpa only [prefixOperator, middleOperator, flag, native, joined,
      Instruction.wordActualKraus, Instruction.actualKraus,
      Instruction.wordActualRecord, Instruction.actualRecord, one_mul] using first
  have last := Instruction.wordActualKraus_append (operations := BitWord.model)
    (services := services) physical sameWires output environment Reference
    ([.native layout.toggleFlagGates] ++ original) [.native layout.toggleFlagGates]
    store joined fixed
  have lastExact : Instruction.wordActualKraus (operations := BitWord.model)
      (services := services) physical sameWires output environment Reference
      (originalWord layout wide (storedWord offset store)) store
      (originalWideOutcomes layout wide physical sameWires (storedWord offset store) outcomes) =
        flag * prefixOperator := by
    simpa only [prefixOperator, flag, native, originalWord, originalWideOutcomes,
      original, joined, fixed, selected, Instruction.wordActualKraus,
      Instruction.actualKraus, one_mul] using last
  have assembled := lastExact.trans (congrArg (fun operator => flag * operator) firstExact)
  exact ((congrArg (fun operator => flag * operator * flag) middle).trans
    (mul_assoc flag middleOperator flag)).trans assembled.symm

/-- Every actual full-capacity record has the original complete common-scalar coherent action. -/
lemma capacity_dyadic_wide_coherent (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width)) (bank : RecordBank ctx (width - 2))
    (separate : ∀ index, (bank.output index).key ∉ offset.storageKeys)
    (environment : oracles.Interpretation) (store : Store ctx)
    (outcomes : WideOutcomes layout physical sameWires)
    {Reference : Register} {Index : Type} [Fintype Index]
    (state : Index → Data) (reference : Index → Reference.Index) (amplitude : Index → ℂ)
    (clean : ∀ index helper, (layout.clean helper).get (state index) = false) :
    (wideKraus (services := services) layout wide physical sameWires offset bank.output
      environment Reference store outcomes).applyVec
        (Instruction.encodedExpansion physical sameWires state reference amplitude) =
      Instruction.encodedExpansion physical sameWires
        (fun index => Instruction.wordLabel
          (originalWord layout wide (storedWord offset store)) (state index)) reference
        (fun index => amplitude index * NormalizedVector.invSqrt2 ^ (width - 2)) := by
  rw [capacity_dyadic_wide_agrees layout wide physical sameWires offset bank.output separate]
  exact capacity_dyadic_original_coherent (services := services)
    layout wide (storedWord offset store) physical sameWires bank environment store
    (originalWideOutcomes layout wide physical sameWires (storedWord offset store) outcomes)
    Reference Index state reference amplitude clean

/-- The actual measured adder's local factor uses its original source word and real outcomes. -/
def wideLocal (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (environment : oracles.Interpretation) (store : Store ctx)
    (outcomes : WideOutcomes layout physical sameWires) : HilbertOperator ctx.register :=
  let flag := (native physical sameWires layout.toggleFlagGates).matrix environment
  (flag : HilbertOperator ctx.register) *
    Scope.localWord (services := services) physical sameWires output environment
      (Adder.originalWord layout.adderLayout wide (storedWord offset store)) store
      (Adder.originalOutcomes layout.adderLayout wide physical sameWires
        (storedWord offset store) outcomes.2.1) * flag

/-- This local factor is the same actual Kraus operator for every external reference. -/
lemma capacity_dyadic_wide_reference (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : ∀ index, (output index).key ∉ offset.storageKeys)
    (environment : oracles.Interpretation) (Reference : Register) (store : Store ctx)
    (outcomes : WideOutcomes layout physical sameWires) :
    referenceLift Reference (wideLocal (services := services) layout wide physical sameWires
      offset output environment store outcomes) =
      wideKraus (services := services) layout wide physical sameWires offset output
        environment Reference store outcomes := by
  unfold wideLocal wideKraus
  rw [referenceLift_mul, referenceLift_mul, Scope.lift_unitary, Scope.localWord_reference]
  rw [← Adder.wideKraus_agrees layout.adderLayout wide physical sameWires
    offset output separate]

/-- The actual wider code has this complete local instrument without an arithmetic certificate. -/
def wideInstrument (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : ∀ index, (output index).key ∉ offset.storageKeys)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    Instrument (wideCode layout wide physical sameWires offset output)
      (WideOutcomes layout physical sameWires) environment where
  record := wideRecord layout wide physical sameWires offset output
  operator := wideLocal layout wide physical sameWires offset output environment.quantum
  blocks := by
    intro Reference History _ state result
    have actual := capacity_dyadic_wide_blocks layout wide physical sameWires offset output
      environment Reference state result
    simp_rw [← capacity_dyadic_wide_reference layout wide physical sameWires offset output
      separate environment.quantum Reference] at actual
    exact actual

end Dyadic

/-- The actual one-bit program supplies its complete deterministic local instrument. -/
def oneInstrument (layout : Measured.Reduction.Layout encoding 1)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord 1))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    Instrument (Dyadic.One.code layout physical sameWires offset) Unit environment where
  record store _ := Dyadic.One.record layout physical sameWires offset store
  operator store _ := Dyadic.One.operator layout physical sameWires offset environment.quantum store
  blocks := by
    intro Reference History _ state result
    have actual := Streaming.native_blocks
      (Dyadic.One.code layout physical sameWires offset)
      (Dyadic.One.record (oracles := oracles) (operations := BitWord.model) (services := services)
        layout physical sameWires offset)
      (Dyadic.One.operator layout physical sameWires offset environment.quantum)
      environment Reference state
      (Dyadic.One.capacity_one_code_execute layout physical sameWires offset
        environment Reference state) result
    simpa only [Scope.lift_unitary] using actual

/-- Every positive capacity uses the proved actual one-bit or wider instrument of the same code. -/
def dyadicInnerActual (layout : Measured.Reduction.Layout encoding width)
    (positive : 0 < width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : ∀ index, (output index).key ∉ offset.storageKeys)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    RecordedInstrument.Packed (Circuit.embed
      (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      (ContextEmbedding.identity ctx) (Dyadic.code layout physical sameWires offset output))
      environment := by
  cases width with
  | zero => omega
  | succ width =>
      cases width with
      | zero =>
          exact (oneInstrument layout physical sameWires offset
            environment).embedIdentity.recorded.pack
      | succ width =>
          exact (Dyadic.wideInstrument layout (by omega) physical sameWires offset output separate
            environment).embedIdentity.recorded.pack

/-- Allocation itself separates every actual dyadic record cell from the complete offset read. -/
lemma capacity_dyadic_bank_avoids {outer inner : RuntimeCtx .quantum} {shape : CShape}
    (cells : ClassicalWorkspace.Cells inner (dyadicShapes width)) (distinct : cells.Distinct)
    (transport : ClassicalWorkspace.Transport outer inner)
    (fresh : cells.TransportSeparated transport) (offset : CInputRef outer shape)
    (index : Fin (width - 2)) :
    ((RecordBank.ofWorkspace cells distinct).output index).key ∉
      (transport.liftInput offset).storageKeys := by
  apply ClassicalWorkspace.Cells.workspaceCells_transportSeparated_avoids_of_mem
    cells transport fresh
  exact ClassicalWorkspace.workspaceCells_refAt_key_mem_keys
    (fun _ : Fin (width - 2) => CShape.finite 2) cells index

/-- Real entry, measured execution and release retain the same full dyadic instrument. -/
def dyadicActual (layout : Measured.Reduction.Layout encoding width) (positive : 0 < width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    RecordedInstrument.Packed (dyadicProgram layout physical sameWires offset) environment :=
  recordedWithCells (dyadicShapes width) (dyadicContinuation layout physical sameWires offset)
    fun cells distinct transport fresh same _ =>
      dyadicInnerActual layout positive physical
        (sameWires.trans (quantumLayout_wires_of_quantumWires same))
        (transport.liftInput offset) (RecordBank.ofWorkspace cells distinct).output
        (capacity_dyadic_bank_avoids cells distinct transport fresh offset) environment

/-- The low modulus copy is the actual paid operation, with its full returned classical record. -/
def copyInstrument (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    Instrument (Native.leaf (allowAllocation := false) (copyLowOp modulus output))
      Unit environment where
  record store _ := Native.step
    (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    (allowAllocation := false) (copyLowOp modulus output) store
  operator _ _ := 1
  blocks := by
    intro Reference History _ state result
    have actual := Reduction.classical_blocks
      (Native.leaf (allowAllocation := false) (copyLowOp modulus output))
      (Native.step (model := .quantum AlgorithmGate.model oracles BitWord.model services)
        (allowAllocation := false) (copyLowOp modulus output)) environment
      (fun reference _ _ input => Native.leaf_execute
        (allowAllocation := false) (copyLowOp modulus output) environment reference input)
      Reference state result
    simpa only [Scope.lift_one] using actual

/-- The real paid copy passes its actual Store to the same original measured reduction scope. -/
def strictInnerActual (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment)
    {inner : RuntimeCtx .quantum} (cells : Cells inner [.unsignedWord width])
    (distinct : cells.Distinct) (transport : Transport ctx inner)
    (fresh : cells.TransportSeparated transport) (same : ctx.quantumWires = inner.quantumWires)
    (extension : WorkspacePrefix ctx inner) :
    RecordedInstrument.Packed
      (strictContinuation layout wide physical sameWires modulus offset
        cells distinct transport fresh same extension) environment := by
  let copied := (copyInstrument (transport.liftInput modulus) cells.head.ref
    environment).embedIdentity.recorded
  let reduced := Scope.actual layout wide physical
    (sameWires.trans (quantumLayout_wires_of_quantumWires same))
    (.storage cells.head.ref.toCStorageRef) (transport.liftInput offset) environment
  letI : Fintype reduced.1 := reduced.2.1
  exact (copied.seq reduced.2.2).pack

/-- Strict-capacity allocation wraps the actual copy and measured body in their real cell scope. -/
def strictActual (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    RecordedInstrument.Packed (strictProgram layout wide physical sameWires modulus offset)
      environment :=
  recordedWithCells [.unsignedWord width]
    (strictContinuation layout wide physical sameWires modulus offset)
    (strictInnerActual layout wide physical sameWires modulus offset environment)

private def identityInstrument
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    Instrument (Circuit.id (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      (allowAllocation := true) ctx) Unit environment where
  record store _ := (store, ())
  operator _ _ := 1
  blocks := by
    intro Reference History _ state result
    rw [Circuit.execute_id_mapClassical]
    have mapped := ExecutionState.mapClassical_block_matrix state
      (fun entry => (entry.1, (entry.2.1, (entry.2.2, ())))) result
    refine mapped.trans ?_
    apply Finset.sum_congr rfl
    intro original _
    simp only [Fintype.sum_unique, Scope.lift_one,
      Matrix.conjTranspose_one, one_mul, mul_one]
    exact Execution.ite_decisions _ _ _ _

private def selectedRecord {First Second : Type} [Fintype First] [Fintype Second]
    {first second : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services)
      ctx ctx true}
    {environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment}
    (head : RecordedInstrument first First environment)
    (tail : RecordedInstrument second Second environment)
    (original : Store ctx × services.HiddenState) :
    First ⊕ Second → (Store ctx × services.HiddenState) × (first.Path ⊕ second.Path)
  | .inl outcome => ((head.record original outcome).1, .inl (head.record original outcome).2)
  | .inr outcome => ((tail.record original outcome).1, .inr (tail.record original outcome).2)

private lemma taggedRecorded_blocks {Outcome Path : Type} [Fintype Outcome] [Fintype Path]
    {code : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx true}
    {environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment}
    (actual : RecordedInstrument code Outcome environment) (tag : code.Path → Path)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) result :
    (((code.execute environment Reference state).mapHistory
      (fun history => (history.1, (history.2.1, tag history.2.2)))).block result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History), ∑ outcome : Outcome,
        if sourceFullRetainedRecord
            (fun entry selected => ((actual.record entry selected).1,
              tag (actual.record entry selected).2)) original outcome = result then
          referenceLift Reference (actual.operator (original.1, original.2.1) outcome) *
            (state.block original).matrix *
              (referenceLift Reference
                (actual.operator (original.1, original.2.1) outcome)).conjTranspose else 0 := by
  have mapped := Instrument.mapClassical_retained_matrix
    (code.execute environment Reference state) (sourceFullRetainedRecord actual.record)
    (fun original outcome =>
      referenceLift Reference (actual.operator (original.1, original.2.1) outcome) *
        (state.block original).matrix *
          (referenceLift Reference
            (actual.operator (original.1, original.2.1) outcome)).conjTranspose)
    (actual.blocks Reference state)
    (fun entry => (entry.1, (entry.2.1, (entry.2.2.1, tag entry.2.2.2)))) result
  have same : (code.execute environment Reference state).mapHistory
      (fun history => (history.1, (history.2.1, tag history.2.2))) =
      (code.execute environment Reference state).mapClassical
        (fun entry => (entry.1, (entry.2.1, (entry.2.2.1, tag entry.2.2.2)))) :=
    ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _
  refine (congrArg (fun current : State ctx Reference
    (services.HiddenState × (History × Path)) => (current.block result).matrix) same).trans
      (mapped.trans ?_)
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro outcome _
  rfl

private def conditionalInstrument {First Second : Type} [Fintype First] [Fintype Second]
    (input : CInputRef ctx .bit)
    {first second : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services)
      ctx ctx true}
    {environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment}
    (head : RecordedInstrument first First environment)
    (tail : RecordedInstrument second Second environment) :
    RecordedInstrument (Circuit.ifBit input first second) (First ⊕ Second) environment where
  record := selectedRecord head tail
  operator original outcome := match outcome with
    | .inl selected => if (original.1.read input).toBool then head.operator original selected else 0
    | .inr selected => if (original.1.read input).toBool then 0 else tail.operator original selected
  blocks := by
    intro Reference History _ state result
    rw [Circuit.execute_ifBit_classical_block]
    simp only [Fintype.sum_bool, Circuit.conditionalClassicalPart]
    rw [taggedRecorded_blocks head Sum.inl, taggedRecorded_blocks tail Sum.inr,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro original _
    rw [Fintype.sum_sum_type]
    apply congrArg₂ (fun left right : HilbertOperator (ctx.register.prod Reference) => left + right)
    · apply Finset.sum_congr rfl
      intro outcome _
      dsimp only [sourceFullRetainedRecord, selectedRecord]
      cases chosen : (original.1.read input).toBool <;>
        simp [ExecutionState.selectClassical_block, chosen, Scope.lift_zero]
    · apply Finset.sum_congr rfl
      intro outcome _
      dsimp only [sourceFullRetainedRecord, selectedRecord]
      cases chosen : (original.1.read input).toBool <;>
        simp [ExecutionState.selectClassical_block, chosen, Scope.lift_zero]

private def conditionalPacked (input : CInputRef ctx .bit)
    {first second : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services)
      ctx ctx true}
    {environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment}
    (head : RecordedInstrument.Packed first environment)
    (tail : RecordedInstrument.Packed second environment) :
    RecordedInstrument.Packed (Circuit.ifBit input first second) environment := by
  letI : Fintype head.1 := head.2.1
  letI : Fintype tail.1 := tail.2.1
  exact (conditionalInstrument input head.2.2 tail.2.2).pack

/-- The exact runtime program retains full input, actual chosen path and all original correlations.
-/
def actual (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    {width : Nat} → (layout : Frame encoding width) →
      (modulus : CInputRef ctx (.unsignedWord (width + 1))) →
      (offset : CInputRef ctx (.unsignedWord width)) →
        RecordedInstrument.Packed (program physical sameWires layout modulus offset) environment
  | 0, _, _, _ => (identityInstrument environment).recorded.pack
  | 1, layout, modulus, offset =>
      conditionalPacked (highInput modulus)
        (dyadicActual layout (by decide) physical sameWires offset environment)
        (identityInstrument environment).recorded.pack
  | width + 2, layout, modulus, offset =>
      conditionalPacked (highInput modulus)
        (dyadicActual layout (by omega) physical sameWires offset environment)
        (strictActual layout (by omega) physical sameWires modulus offset environment)

/-- Every external structural read survives the actual full-capacity inner measurement tuple. -/
lemma capacity_dyadic_inner_read (layout : Measured.Reduction.Layout encoding width)
    (positive : 0 < width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : ∀ index, (output index).key ∉ offset.storageKeys)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) {shape : CShape} (observed : CInputRef ctx shape)
    (safe : ∀ index, (output index).key ∉ observed.storageKeys) :
    let chosen := dyadicInnerActual layout positive physical sameWires offset output
      separate environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome,
      (chosen.2.2.record original outcome).1.1.read observed = original.1.read observed := by
  dsimp only
  cases width with
  | zero => omega
  | succ width =>
      cases width with
      | zero => intros; rfl
      | succ width =>
          intro original outcome
          exact Reduction.adderRecord_read layout.adderLayout (by omega) physical sameWires
            offset output observed safe original.1 outcome.2.1

/-- Releasing the real full-capacity record bank preserves every complete original caller read. -/
lemma capacity_dyadic_read (layout : Measured.Reduction.Layout encoding width)
    (positive : 0 < width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) {shape : CShape} (observed : CInputRef ctx shape) :
    let chosen := dyadicActual layout positive physical sameWires offset environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome,
      (chosen.2.2.record original outcome).1.1.read observed = original.1.read observed := by
  unfold dyadicActual
  apply recordedWithCells_read
  intro inner cells distinct transport fresh same extension
  exact capacity_dyadic_inner_read layout positive physical
    (sameWires.trans (quantumLayout_wires_of_quantumWires same))
    (transport.liftInput offset) (RecordBank.ofWorkspace cells distinct).output
    (capacity_dyadic_bank_avoids cells distinct transport fresh offset) environment
    (transport.liftInput observed)
    (capacity_dyadic_bank_avoids cells distinct transport fresh observed)

/-- Real low-word copying and the original row scope retain every separate original caller read. -/
lemma capacity_strict_inner_read (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment)
    {inner : RuntimeCtx .quantum} (cells : Cells inner [.unsignedWord width])
    (distinct : cells.Distinct) (transport : Transport ctx inner)
    (fresh : cells.TransportSeparated transport) (same : ctx.quantumWires = inner.quantumWires)
    (extension : WorkspacePrefix ctx inner) {shape : CShape} (observed : CInputRef ctx shape) :
    let chosen := strictInnerActual layout wide physical sameWires modulus offset environment
      cells distinct transport fresh same extension
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1.1.read
      (transport.liftInput observed) = original.1.read (transport.liftInput observed) := by
  dsimp only
  intro original outcome
  have safe : cells.head.ref.key ∉ (transport.liftInput observed).storageKeys := by
    cases cells with
    | cons first rest => exact fresh.1 observed
  have row := Scope.actual_read layout wide physical
    (sameWires.trans (quantumLayout_wires_of_quantumWires same))
    (.storage cells.head.ref.toCStorageRef) (transport.liftInput offset) environment
    (transport.liftInput observed)
    ((original.1.applyOp (copyLowOp (transport.liftInput modulus) cells.head.ref)), original.2)
    outcome.2
  exact row.trans (capacity_copyLow_read (transport.liftInput modulus) cells.head.ref original.1
    (transport.liftInput observed) safe)

/-- The actual strict-capacity scope returns each original caller read after its real releases. -/
lemma capacity_strict_read (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) {shape : CShape} (observed : CInputRef ctx shape) :
    let chosen := strictActual layout wide physical sameWires modulus offset environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome,
      (chosen.2.2.record original outcome).1.1.read observed = original.1.read observed := by
  unfold strictActual
  apply recordedWithCells_read
  intro inner cells distinct transport fresh same extension
  exact capacity_strict_inner_read layout wide physical sameWires modulus offset environment
    cells distinct transport fresh same extension observed

/-- Both actual modulus arms and both small-width branches preserve every original caller read. -/
lemma capacity_actual_read (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding width) (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) {shape : CShape} (observed : CInputRef ctx shape) :
    let chosen := actual physical sameWires environment layout modulus offset
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome,
      (chosen.2.2.record original outcome).1.1.read observed = original.1.read observed := by
  dsimp only
  cases width with
  | zero => intros; rfl
  | succ width =>
      cases width with
      | zero =>
          intro original outcome
          cases outcome with
          | inl outcome =>
              exact capacity_dyadic_read layout (by decide) physical sameWires offset
                environment observed original outcome
          | inr outcome => rfl
      | succ width =>
          intro original outcome
          cases outcome with
          | inl outcome =>
              exact capacity_dyadic_read layout (by omega) physical sameWires offset
                environment observed original outcome
          | inr outcome =>
              exact capacity_strict_read layout (by omega) physical sameWires modulus offset
                environment observed original outcome

/-- All actual lexical releases restore the complete original Store on every retained record. -/
lemma capacity_actual_store (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding width) (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := actual physical sameWires environment layout modulus offset
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1.1 = original.1 := by
  dsimp only
  intro original outcome
  apply Store.store_eq_of_storage_reads
  intro shape observed
  exact capacity_actual_read physical sameWires layout modulus offset environment
    (.storage observed) original outcome

/-- Full-capacity allocation and its real measured tuple leave the hidden service state intact. -/
lemma capacity_dyadic_hidden (layout : Measured.Reduction.Layout encoding width)
    (positive : 0 < width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := dyadicActual layout positive physical sameWires offset environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1.2 = original.2 := by
  let property := fun {inner : RuntimeCtx .quantum} (_ : Transport ctx inner)
    (_ : ctx.quantumWires = inner.quantumWires)
    (code : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) inner inner true)
    (chosen : RecordedInstrument.Packed code environment) =>
      letI : Fintype chosen.1 := chosen.2.1
      ∀ original outcome, (chosen.2.2.record original outcome).1.2 = original.2
  unfold dyadicActual recordedWithCells
  apply Scope.recorded_property property
  · intro inner transport same key shape fresh code chosen child original outcome
    exact child (original.1.pushWorkspace key shape fresh, original.2) outcome
  · intro inner cells distinct transport fresh same extension
    dsimp only [property]
    cases width with
    | zero => omega
    | succ width =>
        cases width with
        | zero => intros; rfl
        | succ width => intros; rfl

/-- The actual paid copy and scoped strict row retain their original hidden service state. -/
lemma capacity_strict_hidden (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := strictActual layout wide physical sameWires modulus offset environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1.2 = original.2 := by
  let property := fun {inner : RuntimeCtx .quantum} (_ : Transport ctx inner)
    (_ : ctx.quantumWires = inner.quantumWires)
    (code : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) inner inner true)
    (chosen : RecordedInstrument.Packed code environment) =>
      letI : Fintype chosen.1 := chosen.2.1
      ∀ original outcome, (chosen.2.2.record original outcome).1.2 = original.2
  unfold strictActual recordedWithCells
  apply Scope.recorded_property property
  · intro inner transport same key shape fresh code chosen child original outcome
    exact child (original.1.pushWorkspace key shape fresh, original.2) outcome
  · intro inner cells distinct transport fresh same extension original outcome
    exact Scope.actual_hidden layout wide physical
      (sameWires.trans (quantumLayout_wires_of_quantumWires same))
      (.storage cells.head.ref.toCStorageRef) (transport.liftInput offset) environment
      ((original.1.applyOp (copyLowOp (transport.liftInput modulus) cells.head.ref)), original.2)
      outcome.2

/-- Every real retained dispatcher record preserves the original hidden service state. -/
lemma capacity_actual_hidden (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding width) (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := actual physical sameWires environment layout modulus offset
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1.2 = original.2 := by
  dsimp only
  cases width with
  | zero => intros; rfl
  | succ width =>
      cases width with
      | zero =>
          intro original outcome
          cases outcome with
          | inl outcome =>
              exact capacity_dyadic_hidden layout (by decide) physical sameWires offset
                environment original outcome
          | inr outcome => rfl
      | succ width =>
          intro original outcome
          cases outcome with
          | inl outcome =>
              exact capacity_dyadic_hidden layout (by omega) physical sameWires offset
                environment original outcome
          | inr outcome =>
              exact capacity_strict_hidden layout (by omega) physical sameWires modulus offset
                environment original outcome

/-- The independent full-capacity label is the same original one-bit or measured native word. -/
def dyadicLabel : {width : Nat} → Measured.Reduction.Layout encoding width →
    BitVec width → Data → Data
  | 0, _, _, state => state
  | 1, layout, offset, state =>
      GateSpec.stepList (Dyadic.One.selectedGates layout (offset.getLsbD 0)) state
  | width + 2, layout, offset, state =>
      Instruction.wordLabel (Dyadic.originalWord layout (by omega) offset) state

/-- Full-capacity records have the original common scalar on arbitrary coherent label families. -/
def DyadicAction (layout : Measured.Reduction.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : BitVec width) (operator : HilbertOperator ctx.register) : Prop :=
  ∀ (Reference : Register) (Index : Type) [Fintype Index]
    (state : Index → Data) (reference : Index → Reference.Index) (amplitude : Index → ℂ),
    (∀ index, layout.helpersClean (state index)) →
    (referenceLift Reference operator).applyVec
      (Scope.coherentVector physical sameWires state reference amplitude) =
      Scope.coherentVector physical sameWires
        (fun index => dyadicLabel layout offset (state index)) reference
        (fun index => amplitude index * NormalizedVector.invSqrt2 ^ (width - 2))

/-- The actual one-bit instrument acts coherently on the complete original label and reference. -/
lemma capacity_one_coherent (layout : Measured.Reduction.Layout encoding 1)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord 1)) (environment : oracles.Interpretation)
    (store : Store ctx) :
    DyadicAction layout physical sameWires (storedWord offset store)
      (Dyadic.One.operator layout physical sameWires offset environment store) := by
  intro Reference Index _ state reference amplitude _clean
  rw [Scope.lift_unitary, Dyadic.One.capacity_one_operator_selected]
  have nativeAction := Instruction.nativeWord_actual_coherent_reference
    (operations := BitWord.model) (services := ClassicalOracleModel.empty) (records := 0)
    physical sameWires Fin.elim0 environment
    (Dyadic.One.selectedGates layout ((storedWord offset store).getLsbD 0)) store ((), ())
    state reference amplitude
  simpa only [Scope.coherentVector, dyadicLabel, Instruction.wordActualKraus,
    Instruction.actualKraus, native, one_mul, Nat.reduceSub, pow_zero, mul_one]
    using nativeAction

/-- Every actual inner dyadic outcome has the same original complete-label action. -/
lemma capacity_dyadic_inner_action (layout : Measured.Reduction.Layout encoding width)
    (positive : 0 < width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width)) (bank : RecordBank ctx (width - 2))
    (separate : ∀ index, (bank.output index).key ∉ offset.storageKeys)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := dyadicInnerActual layout positive physical sameWires offset bank.output
      separate environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, DyadicAction layout physical sameWires (storedWord offset original.1)
      (chosen.2.2.operator original outcome) := by
  dsimp only
  cases width with
  | zero => omega
  | succ width =>
      cases width with
      | zero =>
          intro original outcome
          exact capacity_one_coherent layout physical sameWires offset
            environment.quantum original.1
      | succ width =>
          dsimp only [dyadicInnerActual, RecordedInstrument.pack, Instrument.recorded,
            Instrument.embedIdentity, Dyadic.wideInstrument]
          intro original outcome Reference Index _ state reference amplitude clean
          change (referenceLift Reference (Dyadic.wideLocal layout (by omega) physical sameWires
            offset bank.output environment.quantum original.1 outcome)).applyVec _ = _
          rw [Dyadic.capacity_dyadic_wide_reference (services := services)
            layout (by omega) physical sameWires offset bank.output separate
            environment.quantum Reference original.1 outcome]
          exact Dyadic.capacity_dyadic_wide_coherent layout (by omega) physical sameWires
            offset bank separate environment.quantum original.1 outcome
            state reference amplitude clean

/-- Actual fresh allocation transports the same full-capacity action at the original offset read. -/
lemma capacity_dyadic_action (layout : Measured.Reduction.Layout encoding width)
    (positive : 0 < width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (before : Store ctx) :
    let chosen := dyadicActual layout positive physical sameWires offset environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, DyadicAction layout physical sameWires (storedWord offset before)
      (chosen.2.2.operator (before, hidden) outcome) := by
  let property := fun {inner : RuntimeCtx .quantum} (transport : Transport ctx inner)
    (same : ctx.quantumWires = inner.quantumWires)
    (code : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) inner inner true)
    (chosen : RecordedInstrument.Packed code environment) =>
      letI : Fintype chosen.1 := chosen.2.1
      ∀ original outcome, transport.ReadsAs before original.1 →
        DyadicAction layout physical
          (sameWires.trans (quantumLayout_wires_of_quantumWires same))
          (storedWord offset before) (chosen.2.2.operator original outcome)
  have allocated : property (Transport.id ctx) rfl
      (dyadicProgram layout physical sameWires offset)
      (dyadicActual layout positive physical sameWires offset environment) := by
    unfold dyadicProgram dyadicActual recordedWithCells withCellsWithQuantumWires
    apply Scope.recorded_property property
    · intro inner transport same key shape fresh code chosen child original outcome reads
      exact child (original.1.pushWorkspace key shape fresh, original.2) outcome
        (transport.workspaceTransport_readsAs_pushWorkspace key shape fresh reads)
    · intro inner cells distinct transport fresh same extension original outcome reads
      have offsetRead : storedWord (transport.liftInput offset) original.1 =
          storedWord offset before := by unfold storedWord; rw [reads offset]
      have action := capacity_dyadic_inner_action layout positive physical
        (sameWires.trans (quantumLayout_wires_of_quantumWires same))
        (transport.liftInput offset) (RecordBank.ofWorkspace cells distinct)
        (capacity_dyadic_bank_avoids cells distinct transport fresh offset)
        environment original outcome
      simpa only [offsetRead] using action
  dsimp only
  intro hidden outcome
  exact allocated (before, hidden) outcome (Transport.workspaceTransport_readsAs_id before)

/-- The actual paid copy feeds the original full label action with its genuinely read modulus. -/
lemma capacity_strict_action (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (before : Store ctx) :
    let chosen := strictActual layout wide physical sameWires modulus offset environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (before, hidden) outcome = 0 ∨
      Scope.RowAction layout wide physical sameWires
        (BitVec.ofNat width (storedWord modulus before).toNat) (storedWord offset before)
        (chosen.2.2.operator (before, hidden) outcome) := by
  let property := fun {inner : RuntimeCtx .quantum} (transport : Transport ctx inner)
    (same : ctx.quantumWires = inner.quantumWires)
    (code : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) inner inner true)
    (chosen : RecordedInstrument.Packed code environment) =>
      letI : Fintype chosen.1 := chosen.2.1
      ∀ original outcome, transport.ReadsAs before original.1 →
        chosen.2.2.operator original outcome = 0 ∨
          Scope.RowAction layout wide physical
            (sameWires.trans (quantumLayout_wires_of_quantumWires same))
            (BitVec.ofNat width (storedWord modulus before).toNat) (storedWord offset before)
            (chosen.2.2.operator original outcome)
  have allocated : property (Transport.id ctx) rfl
      (strictProgram layout wide physical sameWires modulus offset)
      (strictActual layout wide physical sameWires modulus offset environment) := by
    unfold strictProgram strictActual recordedWithCells withCellsWithQuantumWires
    apply Scope.recorded_property property
    · intro inner transport same key shape fresh code chosen child original outcome reads
      exact child (original.1.pushWorkspace key shape fresh, original.2) outcome
        (transport.workspaceTransport_readsAs_pushWorkspace key shape fresh reads)
    · intro inner cells distinct transport fresh same extension original outcome reads
      let copied := original.1.applyOp (copyLowOp (transport.liftInput modulus) cells.head.ref)
      have modulusRead : storedWord (.storage cells.head.ref.toCStorageRef) copied =
          BitVec.ofNat width (storedWord modulus before).toNat := by
        rw [capacity_copyLow_word]
        unfold storedWord
        rw [reads modulus]
      have safe : cells.head.ref.key ∉ (transport.liftInput offset).storageKeys := by
        cases cells with
        | cons first rest => exact fresh.1 offset
      have offsetRead : storedWord (transport.liftInput offset) copied =
          storedWord offset before := by
        unfold storedWord
        rw [capacity_copyLow_read _ _ _ _ safe, reads offset]
      have action := Scope.actual_action layout wide physical
        (sameWires.trans (quantumLayout_wires_of_quantumWires same))
        (.storage cells.head.ref.toCStorageRef) (transport.liftInput offset)
        environment copied original.2 outcome.2
      simpa only [strictInnerActual, RecordedInstrument.pack, RecordedInstrument.seq,
        Instrument.recorded, Instrument.embedIdentity, copyInstrument, Native.step,
        BitWord.instructionStep, modulusRead, offsetRead, mul_one] using action
  dsimp only
  intro hidden outcome
  exact allocated (before, hidden) outcome (Transport.workspaceTransport_readsAs_id before)

/-- Mathematical original-label action, interpreted only after the actual modulus has been read. -/
def capacityLabel : {width : Nat} → Frame encoding width → Nat → BitVec width → Data → Data
  | 0, _, _, _, state => state
  | 1, layout, modulus, offset, state =>
      if modulus = 2 then dyadicLabel layout offset state else state
  | width + 2, layout, modulus, offset, state =>
      if modulus = 2 ^ (width + 2) then dyadicLabel layout offset state else
        Instruction.wordLabel
          (layout.modularWord (by omega) (BitVec.ofNat (width + 2) modulus) offset) state

/-- Only the original two measured-adder helpers constrain the coherent action domain. -/
def capacityClean : {width : Nat} → Frame encoding width → Data → Prop
  | 0, _, _ => True
  | _ + 1, layout, state => layout.helpersClean state

/-- The actual selected measurement family determines its common scalar. -/
def capacityScalar : {width : Nat} → Nat → BitVec width → ℂ
  | 0, _, _ => 1
  | 1, _, _ => 1
  | width + 2, modulus, offset =>
      if modulus = 2 ^ (width + 2) then NormalizedVector.invSqrt2 ^ width
        else Scope.rowScalar offset

/-- The complete modular label action retains arbitrary dirty data and the full external reference.
-/
def ModularAction (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding width) (modulus : Nat) (offset : BitVec width)
    (operator : HilbertOperator ctx.register) : Prop :=
  ∀ (Reference : Register) (Index : Type) [Fintype Index]
    (state : Index → Data) (reference : Index → Reference.Index) (amplitude : Index → ℂ),
    (∀ index, capacityClean layout (state index)) →
    (referenceLift Reference operator).applyVec
      (Scope.coherentVector physical sameWires state reference amplitude) =
      Scope.coherentVector physical sameWires
        (fun index => capacityLabel layout modulus offset (state index)) reference
        (fun index => amplitude index * capacityScalar modulus offset)

/-- Every retained real dispatcher record is zero or the original complete modular label action.
The high-bit decision comes from the actual extended modulus, including the full-capacity case.
-/
lemma capacity_actual_action (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding width) (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (before : Store ctx)
    (fitted : (storedWord modulus before).toNat ≤ 2 ^ width) :
    let chosen := actual physical sameWires environment layout modulus offset
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (before, hidden) outcome = 0 ∨
      ModularAction physical sameWires layout (storedWord modulus before).toNat
        (storedWord offset before) (chosen.2.2.operator (before, hidden) outcome) := by
  dsimp only
  cases width with
  | zero =>
      intro hidden outcome
      right
      intro Reference Index _ state reference amplitude _clean
      change (referenceLift Reference (1 : HilbertOperator ctx.register)).applyVec _ = _
      simp only [Scope.lift_one, HilbertOperator.one_applyVec, capacityLabel,
        capacityScalar, mul_one]
  | succ width =>
      cases width with
      | zero =>
          dsimp only [actual, conditionalPacked, RecordedInstrument.pack, conditionalInstrument]
          intro hidden outcome
          have read := capacity_high_read modulus before fitted
          by_cases full : (storedWord modulus before).toNat = 2
          · have selected : (before.read (highInput modulus)).toBool = true := by
              simpa only [Nat.pow_one, full, decide_true] using read
            cases outcome with
            | inl outcome =>
                simp only [selected, ite_true]
                right
                have action := capacity_dyadic_action layout (by decide) physical sameWires
                  offset environment before hidden outcome
                simpa only [ModularAction, capacityClean, capacityLabel, capacityScalar,
                  ite_eq_left full, DyadicAction, Nat.reduceAdd, Nat.reduceSub, pow_zero, mul_one]
                  using action
            | inr outcome => exact Or.inl (by simp only [selected, ite_true])
          · have selected : (before.read (highInput modulus)).toBool = false := by
              simpa only [Nat.pow_one, full, decide_false] using read
            cases outcome with
            | inl outcome => exact Or.inl (by simp only [selected, Bool.false_eq_true, ite_false])
            | inr outcome =>
                simp only [selected, Bool.false_eq_true, ite_false]
                right
                intro Reference Index _ state reference amplitude _clean
                change (referenceLift Reference (1 : HilbertOperator ctx.register)).applyVec _ = _
                simp only [Scope.lift_one, HilbertOperator.one_applyVec, capacityLabel,
                  capacityScalar, ite_eq_right full, mul_one]
      | succ width =>
          dsimp only [actual, conditionalPacked, RecordedInstrument.pack, conditionalInstrument]
          intro hidden outcome
          have read := capacity_high_read modulus before fitted
          by_cases full : (storedWord modulus before).toNat = 2 ^ (width + 2)
          · have selected : (before.read (highInput modulus)).toBool = true := by
              simpa only [full, decide_true] using read
            cases outcome with
            | inl outcome =>
                simp only [selected, ite_true]
                right
                have action := capacity_dyadic_action layout (by omega) physical sameWires
                  offset environment before hidden outcome
                have subtraction : width + 1 + 1 - 2 = width := by omega
                simpa only [ModularAction, capacityClean, capacityLabel, capacityScalar,
                  ite_eq_left full, DyadicAction, subtraction] using action
            | inr outcome => exact Or.inl (by simp only [selected, ite_true])
          · have selected : (before.read (highInput modulus)).toBool = false := by
              simpa only [full, decide_false] using read
            cases outcome with
            | inl outcome => exact Or.inl (by simp only [selected, Bool.false_eq_true, ite_false])
            | inr outcome =>
                simp only [selected, Bool.false_eq_true, ite_false]
                have action := capacity_strict_action layout (by omega) physical sameWires
                  modulus offset environment before hidden outcome
                simpa only [ModularAction, capacityClean, capacityLabel, capacityScalar,
                  ite_eq_right full, Scope.RowAction] using action

private lemma capacity_one_toNat (value : BitVec 1) :
    value.toNat = (value.getLsbD 0).toNat := by
  change value.toNat = (value.toNat.testBit 0).toNat
  have bounded := value.isLt
  have cases : value.toNat = 0 ∨ value.toNat = 1 := by
    change value.toNat < 2 at bounded
    omega
  rcases cases with equal | equal <;> simp [equal]

private lemma capacity_one_sourceNat (layout : Measured.Reduction.Layout encoding 1)
    (state : Data) : (layout.sourceWord state).toNat = ((layout.target 0).get state).toNat := by
  rw [capacity_one_toNat]
  exact congrArg Bool.toNat (layout.comparisonSourceWord_bit state 0 (by decide))

/-- The actual one-bit target update retains every other original frame coordinate. -/
lemma capacity_one_frame (layout : Measured.Reduction.Layout encoding 1) (offset : Bool)
    (state : Data) (clean : layout.helpersClean state) (flagClean : layout.flag.get state = false) :
    layout.FrameInvariant state
      (GateSpec.stepList (Dyadic.One.selectedGates layout offset) state) := by
  rw [Dyadic.One.capacity_one_selectedGates_step layout offset state flagClean]
  split
  · constructor
    · intro helper
      exact (get_flip_of_wire_ne (layout.target 0) (layout.clean helper)
        (layout.wire_ne (by intro impossible; cases impossible)) state).trans (clean helper)
    · intro index
      exact get_flip_of_wire_ne (layout.target 0) (layout.bit (.inl index))
        (layout.wire_ne (by intro impossible; cases impossible)) state
    · intro index
      exact Fin.elim0 index
    · intro observed outside
      have targetOutside : (layout.target 0).wire ≠ observed := outside (.inr (.inl 0))
      rw [(layout.target 0).encode_flip, WireAddress.bit_flipBit_of_ne targetOutside]
  · exact Measured.Reduction.Layout.frameInvariant_initial layout state clean

/-- The original target value at zero capacity is zero; positive capacities read actual target bits.
-/
def capacityTarget : {width : Nat} → Frame encoding width → Data → Nat
  | 0, _, _ => 0
  | _ + 1, layout, state => (layout.sourceWord state).toNat

/-- The original two quantum controls determine the active positive-width sector. -/
def capacityActive : {width : Nat} → Frame encoding width → Data → Bool
  | 0, _, _ => false
  | _ + 1, layout, state => layout.activeValue state

/-- Positive-width input uses the original physically initialized reduction flag. -/
def capacityFlagClean : {width : Nat} → Frame encoding width → Data → Prop
  | 0, _, _ => True
  | _ + 1, layout, state => layout.flag.get state = false

/-- The complete independent modular output holds for every original positive fitted modulus. -/
lemma capacity_label_output (layout : Frame encoding width) (modulus : Nat)
    (positive : 0 < modulus) (fitted : modulus ≤ 2 ^ width) (offset : BitVec width)
    (constantBound : offset.toNat < modulus) (state : Data)
    (inputBound : capacityTarget layout state < modulus)
    (clean : capacityClean layout state) (flagClean : capacityFlagClean layout state) :
    capacityTarget layout (capacityLabel layout modulus offset state) =
      Measured.Reduction.output modulus offset.toNat (capacityTarget layout state)
        (capacityActive layout state) := by
  cases width with
  | zero => rfl
  | succ width =>
      cases width with
      | zero =>
          by_cases full : modulus = 2
          · rw [full]
            simp only [capacityLabel, ite_true, dyadicLabel, capacityTarget, capacityActive]
            have result := Dyadic.One.capacity_one_selectedGates_output layout
              (offset.getLsbD 0) state flagClean
            rw [capacity_one_sourceNat layout, capacity_one_sourceNat layout,
              capacity_one_toNat offset]
            exact result
          · have unit : modulus = 1 := by norm_num at fitted; omega
            have offsetZero : offset.toNat = 0 := by omega
            have inputZero : (layout.sourceWord state).toNat = 0 := by
              change (layout.sourceWord state).toNat < modulus at inputBound
              omega
            simp only [capacityLabel, ite_eq_right full, capacityTarget, capacityActive,
              offsetZero, inputZero, Measured.Reduction.output, Nat.add_zero,
              Nat.zero_mod, ite_self]
      | succ width =>
          by_cases full : modulus = 2 ^ (width + 2)
          · simp only [capacityLabel, ite_eq_left full, dyadicLabel,
              capacityTarget, capacityActive]
            rw [full]
            exact Dyadic.capacity_dyadic_output layout (by omega) offset state clean flagClean
          · have strict : modulus < 2 ^ (width + 2) := lt_of_le_of_ne fitted full
            have low : (BitVec.ofNat (width + 2) modulus).toNat = modulus := by
              exact Nat.mod_eq_of_lt strict
            simp only [capacityLabel, ite_eq_right full, capacityTarget, capacityActive]
            have result := Measured.Reduction.Layout.modularWord_target_nat layout (by omega)
              (BitVec.ofNat (width + 2) modulus) offset (by simpa only [low] using constantBound)
              state (by simpa only [low, capacityTarget] using inputBound) clean flagClean
            simpa only [low] using result

/-- The exact complete action restores its actual initialized flag on every original domain case. -/
lemma capacity_label_flag (layout : Frame encoding width) (modulus : Nat)
    (fitted : modulus ≤ 2 ^ width) (offset : BitVec width)
    (constantBound : offset.toNat < modulus) (state : Data)
    (inputBound : capacityTarget layout state < modulus)
    (clean : capacityClean layout state) (flagClean : capacityFlagClean layout state) :
    capacityFlagClean layout (capacityLabel layout modulus offset state) := by
  cases width with
  | zero => trivial
  | succ width =>
      cases width with
      | zero =>
          by_cases full : modulus = 2
          · have result := Dyadic.One.capacity_one_selectedGates_flag layout
              (offset.getLsbD 0) state flagClean
            simpa only [capacityFlagClean, capacityLabel, ite_eq_left full, dyadicLabel]
              using result
          · simpa only [capacityFlagClean, capacityLabel, ite_eq_right full] using flagClean
      | succ width =>
          by_cases full : modulus = 2 ^ (width + 2)
          · simpa only [capacityFlagClean, capacityLabel, ite_eq_left full, dyadicLabel] using
              Dyadic.capacity_dyadic_flag layout (by omega) offset state clean flagClean
          · have strict : modulus < 2 ^ (width + 2) := lt_of_le_of_ne fitted full
            have low : (BitVec.ofNat (width + 2) modulus).toNat = modulus :=
              Nat.mod_eq_of_lt strict
            have result := Measured.Reduction.Layout.modularWord_flag_zero layout (by omega)
              (BitVec.ofNat (width + 2) modulus) offset (by simpa only [low] using constantBound)
              state (by simpa only [low, capacityTarget] using inputBound) clean flagClean
            simpa only [capacityFlagClean, capacityLabel, ite_eq_right full] using result

/-- Zero capacity keeps the complete label; positive capacity keeps all original frame coordinates.
-/
def capacityFrame : {width : Nat} → Frame encoding width → Data → Data → Prop
  | 0, _, initial, final => final = initial
  | _ + 1, layout, initial, final => layout.FrameInvariant initial final

/-- Full-capacity, strict-capacity and small-width actions restore every non-target frame system. -/
lemma capacity_label_frame (layout : Frame encoding width) (modulus : Nat) (offset : BitVec width)
    (state : Data) (clean : capacityClean layout state)
    (flagClean : capacityFlagClean layout state) :
    capacityFrame layout state (capacityLabel layout modulus offset state) := by
  cases width with
  | zero => rfl
  | succ width =>
      cases width with
      | zero =>
          by_cases full : modulus = 2
          · simpa only [capacityFrame, capacityLabel, ite_eq_left full, dyadicLabel] using
              capacity_one_frame layout (offset.getLsbD 0) state clean flagClean
          · simpa only [capacityFrame, capacityLabel, ite_eq_right full] using
              Measured.Reduction.Layout.frameInvariant_initial layout state clean
      | succ width =>
          by_cases full : modulus = 2 ^ (width + 2)
          · simpa only [capacityFrame, capacityLabel, ite_eq_left full, dyadicLabel] using
              Dyadic.capacity_dyadic_frame layout (by omega) offset state clean
          · simpa only [capacityFrame, capacityLabel, ite_eq_right full] using
              Measured.Reduction.Layout.modularWord_frame layout (by omega)
                (BitVec.ofNat (width + 2) modulus) offset state clean

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity
