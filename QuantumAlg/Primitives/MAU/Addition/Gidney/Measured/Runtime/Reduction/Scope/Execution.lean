/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Scope.Program
import all QuantumAlg.Core.Execution.Instrument.Allocation

/-!
# The actual complete retained instrument through the measured row's lexical scopes

The local matrices below are exactly the previously proved actual Kraus
matrices with the reference identity factored out. The existing instrument
allocator then wraps that same specified record in the actual push/pop order.
The program never receives an action certificate or chooses a new witness.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction.Scope

noncomputable section

open Execution ClassicalWorkspace EncodedBit Instrument
open scoped BigOperators

attribute [local instance] Classical.decEq

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}

private lemma lift_one (Reference : Register) :
    referenceLift Reference (1 : HilbertOperator ctx.register) = 1 := by
  ext row column
  have same : row = column ↔ row.1 = column.1 ∧ row.2 = column.2 := Prod.ext_iff
  by_cases localSame : row.1 = column.1 <;> by_cases refSame : row.2 = column.2 <;>
    simp [referenceLift, Matrix.one_apply, same, localSame, refSame]

private lemma lift_zero (Reference : Register) :
    referenceLift Reference (0 : HilbertOperator ctx.register) = 0 := by
  ext row column
  simp only [referenceLift, Matrix.zero_apply, zero_mul]

private lemma lift_unitary (Reference : Register) (operator : UnitaryOperator ctx.register) :
    referenceLift Reference (operator : HilbertOperator ctx.register) =
      (UnitaryOperator.prodTensor operator (1 : UnitaryOperator Reference) :
        HilbertOperator (ctx.register.prod Reference)) := by
  ext row column
  rw [UnitaryOperator.unitaryOperator_prodTensor_apply]
  rfl

private lemma lift_projector {Outcome : Type} [DecidableEq Outcome]
    (Reference : Register) (readout : ctx.register.Index → Outcome) (outcome : Outcome) :
    referenceLift Reference (ZMeasurement.projector readout outcome) =
      ZMeasurement.projector (fun entry : (ctx.register.prod Reference).Index =>
        readout entry.1) outcome := by
  ext row column
  have same : row = column ↔ row.1 = column.1 ∧ row.2 = column.2 := Prod.ext_iff
  by_cases localSame : row.1 = column.1 <;> by_cases refSame : row.2 = column.2 <;>
    simp [referenceLift, ZMeasurement.projector, Matrix.diagonal_apply,
      same, localSame, refSame]

/-- The actual old instruction's local matrix, with its reference factor written separately. -/
def localInstruction {records : Nat} (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin records → CWriteRef ctx (.finite 2)) (environment : oracles.Interpretation)
    (instruction : Instruction encoding records) (store : Store ctx) :
    instruction.PhysicalOutcome physical sameWires → HilbertOperator ctx.register :=
  match instruction with
  | .native gates => fun _ => (native physical sameWires gates).matrix environment
  | .vent target _ => fun outcome =>
      ((MeasuredUncompute.placedCorrection target physical ctx sameWires outcome).matrix
        environment : HilbertOperator ctx.register) *
      ZMeasurement.projector (fun basis : ctx.register.Index =>
        basis (MeasuredUncompute.placedWire target physical ctx sameWires)) outcome *
      ((MeasuredUncompute.placedHadamard target physical ctx sameWires).matrix environment :
        HilbertOperator ctx.register)
  | .phase target record => fun _ =>
      (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
        (Instruction.phaseProgram physical target
          (store.read (.storage (output record).toCStorageRef)).toFin)).matrix environment

/-- Every actual instruction is local on the full quantum bank and the arbitrary reference. -/
lemma localInstruction_reference {records : Nat} (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin records → CWriteRef ctx (.finite 2)) (environment : oracles.Interpretation)
    (instruction : Instruction encoding records) (Reference : Register) (store : Store ctx)
    (outcome : instruction.PhysicalOutcome physical sameWires) :
    referenceLift Reference (localInstruction physical sameWires output environment
      instruction store outcome) =
      Instruction.actualKraus physical sameWires output environment Reference
        instruction store outcome := by
  cases instruction with
  | native gates => exact lift_unitary Reference _
  | phase target record => exact lift_unitary Reference _
  | vent target record =>
      dsimp only [Instruction.PhysicalOutcome] at outcome
      dsimp only [localInstruction, Instruction.actualKraus, MeasuredUncompute.placedKraus]
      rw [referenceLift_mul, referenceLift_mul, lift_unitary, lift_projector, lift_unitary]

/-- Local factors follow the same chronological stores and the same physical outcome tuple. -/
def localWord {records : Nat} (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin records → CWriteRef ctx (.finite 2)) (environment : oracles.Interpretation) :
    (word : List (Instruction encoding records)) → Store ctx →
      Instruction.WordOutcomes physical sameWires word → HilbertOperator ctx.register
  | [], _, _ => 1
  | instruction :: rest, store, outcomes =>
      let first := instruction.actualRecord (oracles := oracles) (operations := BitWord.model)
        (services := services) physical sameWires output store outcomes.1
      localWord physical sameWires output environment rest first.1 outcomes.2 *
        localInstruction physical sameWires output environment instruction store outcomes.1

/-- The reference factorization preserves every outcome-selected phase and overwritten record. -/
lemma localWord_reference {records : Nat} (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin records → CWriteRef ctx (.finite 2)) (environment : oracles.Interpretation)
    (Reference : Register) :
    ∀ (word : List (Instruction encoding records)) (store : Store ctx)
      (outcomes : Instruction.WordOutcomes physical sameWires word),
    referenceLift Reference (localWord (services := services)
      physical sameWires output environment word store outcomes) =
      Instruction.wordActualKraus (operations := BitWord.model) (services := services)
        physical sameWires output environment Reference word store outcomes := by
  intro word
  induction word with
  | nil => intros; exact lift_one Reference
  | cons instruction rest ih =>
      intro store outcomes
      rw [localWord, referenceLift_mul, ih, localInstruction_reference]
      rfl

/-- The exact zero/active actual operator, expressed as a local matrix for the retained instrument.
-/
def localCode (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (environment : oracles.Interpretation)
    (store : Store ctx) (outcomes : CodeOutcomes layout physical sameWires) :
    HilbertOperator ctx.register :=
  match outcomes.2 with
  | .inl _ => if storedWord offset store = 0 then 1 else 0
  | .inr running => if storedWord offset store = 0 then 0 else
      let current := bodyInput (oracles := oracles) (services := services)
        modulus offset scratch store
      localWord (services := services) physical sameWires output environment
        (originalBodyWord layout wide (storedWord scratch.thresholdRead current)
          (storedWord offset current))
        (comparisonRecord (oracles := oracles) (services := services)
          layout wide physical sameWires scratch.thresholdRead scratch current).1
        (originalBodyOutcomes layout wide physical sameWires
          (storedWord scratch.thresholdRead current) (storedWord offset current) running.2)

/-- The local operator is the already-proved actual full-code operator beside every reference. -/
lemma localCode_reference (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : Separated modulus offset scratch output) (environment : oracles.Interpretation)
    (Reference : Register) (store : Store ctx) (outcomes : CodeOutcomes layout physical sameWires) :
    referenceLift Reference (localCode (services := services) layout wide physical sameWires
      modulus offset scratch output environment store outcomes) =
      codeKraus (services := services) layout wide physical sameWires modulus offset scratch output
        environment Reference store outcomes := by
  rw [codeKraus_read layout wide physical sameWires modulus offset scratch output
    separate.negative_source]
  rcases outcomes with ⟨ignored, selected⟩
  cases selected with
  | inl zero =>
      by_cases actual : storedWord offset store = 0
      · simp only [localCode, ite_eq_left actual, lift_one]
      · simp only [localCode, ite_eq_right actual, lift_zero]
  | inr running =>
      by_cases actual : storedWord offset store = 0
      · simp only [localCode, ite_eq_left actual, lift_zero]
      · simp only [localCode, ite_eq_right actual]
        rw [bodyKraus_agrees layout wide physical sameWires offset scratch output
          separate.toBodySeparated]
        exact localWord_reference physical sameWires output environment Reference _ _ _

/-- The actual row's complete records supply the existing full instrument interface. -/
def rowInstrument (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : Separated modulus offset scratch output)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    Instrument (Reduction.code layout wide physical sameWires modulus offset scratch output)
      (CodeOutcomes layout physical sameWires) environment where
  record := codeRecord layout wide physical sameWires modulus offset scratch output
  operator := localCode layout wide physical sameWires modulus offset scratch output
    environment.quantum
  blocks := by
    intro Reference History _ state result
    have actual := code_blocks layout wide physical sameWires modulus offset scratch output
      environment Reference state result
    simp_rw [← localCode_reference layout wide physical sameWires modulus offset scratch output
      separate environment.quantum Reference] at actual
    exact actual

/-- The supplied child instrument uses the allocator's actual separation and identity embedding. -/
def innerActual (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment)
    {inner : RuntimeCtx .quantum} (cells : Cells inner (shapes width))
    (distinct : cells.Distinct) (transport : Transport ctx inner)
    (fresh : cells.TransportSeparated transport) (same : ctx.quantumWires = inner.quantumWires) :
    RecordedInstrument.Packed (Circuit.embed
      (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      (ContextEmbedding.identity inner)
      (body layout wide physical sameWires modulus offset cells distinct transport same))
      environment :=
  ((rowInstrument layout wide physical
    (sameWires.trans (quantumLayout_wires_of_quantumWires same))
    (transport.liftInput modulus) (transport.liftInput offset) (scratch cells)
    (bank cells distinct).output (separated cells distinct transport fresh modulus offset)
    environment).embedIdentity).recorded.pack

/-- The existing allocator wraps that exact child through the actual classical push/pop spine. -/
def actual (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    RecordedInstrument.Packed (program layout wide physical sameWires modulus offset) environment :=
  recordedWithCells (shapes width) (continuation layout wide physical sameWires modulus offset)
    fun cells distinct transport fresh same _ =>
    innerActual layout wide physical sameWires modulus offset environment
      cells distinct transport fresh same

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction.Scope
