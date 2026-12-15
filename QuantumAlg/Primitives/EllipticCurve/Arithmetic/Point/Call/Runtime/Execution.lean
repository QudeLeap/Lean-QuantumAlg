/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Runtime.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Record.Execution
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Scope.Scratch.Controlled

/-!
# The actual runtime call on its original modulus support

The complete scoped EEA records are fixed before the modulus or joint state.
Their full original input survives every control envelope, save, measured
reset and paid phase correction. The common call then executes its genuine
prefix, every reset outcome and its genuine tail, with arbitrary Reference,
service state, prior history and subnormalized mass.

The operator uses the original intrinsic EEA at the actual runtime value and
the concrete runtime save and recomputation programs. No sparse-complement
representation, clean-pool assertion or caller-supplied arithmetic body is
needed. Storage separation concerns only the actual reset outputs, mask and
phase scratch; it does not remove any measured quantum outcome.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Runtime

noncomputable section

open Execution EncodedBit
open Inversion.Runtime.Whole.Scope

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

/-- A fixed native instruction has its complete execution record on every support predicate. -/
private lemma native_supported_record {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel} {allowAllocation : Bool}
    (program : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (environment : (Control.model services).Environment) (predicate : Store ctx → Prop) :
    Circuit.HasStoreUnitaryRecordOn predicate
      (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
        (allowAllocation := allowAllocation) program)
      (MeasuredUncompute.Recompute.Hybrid.nativeRecord
        (services := services) (allowAllocation := allowAllocation) program)
      (fun _ => program.matrix environment.quantum) environment := by
  intro Reference History finite state _supported
  exact MeasuredUncompute.Recompute.Hybrid.native_hasRecord
    (services := services) (allowAllocation := allowAllocation) program environment Reference state

/-- A symbolic call layout fixes the actual swap record for each physical placement. -/
private lemma swap_supported_record
    {Data : Type} {encoding : BinaryLabelEncoding Data} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (frame : Layout encoding capacity ctx)
    (environment : (Control.model services).Environment) (predicate : Store ctx → Prop) :
    Circuit.HasStoreUnitaryRecordOn predicate (swap (services := services) frame)
      (MeasuredUncompute.Recompute.Hybrid.nativeRecord
        (services := services) (allowAllocation := true)
        (Control.placed capacity frame.window (Swap.windowProgram capacity)))
      (fun _ => (Control.placed capacity frame.window (Swap.windowProgram capacity)).matrix
        environment.quantum) environment :=
  native_supported_record (ctx := ctx) (services := services) (allowAllocation := true)
    (Control.placed capacity frame.window (Swap.windowProgram capacity)) environment predicate

variable (w : Nat) {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (bank : OwnedBank ctx) (positions : Fin (w + 1) ↪ Fin bank.count)
  (placement : ∀ index,
    (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wire
        ((word w .numerator).bit index).wire = bank.layout.wire (positions index))
  (results : Reset.Storage.ResultFrame ctx (w + 1)) (scratch : CWriteRef ctx .bit)
  (source : CInputRef ctx (.unsignedWord (w + 1)))
  (stream : Fin 2) (windowWidth : Nat) (bounded : windowWidth ≤ 15)

/-- The actual controlled EEA programs have one chronological path family. -/
private abbrev BankRecords : Type :=
  (role : Inversion.Runtime.FoldPlacement.Role) → (backwards : Bool) →
    (mode : Control.Mode) → Store ctx → Store ctx ×
      (Control.code (w + 1) stream windowWidth bounded (windowPlacement w sameWires) mode
        (Scratch.code (services := services) role backwards sameWires source)).Path

/-- Every actual EEA path preserves the stored modulus input. -/
private def bankRecordsRead
    (records : BankRecords (services := services) w sameWires source stream windowWidth bounded) :
    Prop :=
  ∀ role backwards mode store,
    (records role backwards mode store).1.read source = store.read source

/-- The original supported EEA child contracts use the same fixed complete record family. -/
private def bankRecordsCorrect
    (records : BankRecords (services := services) w sameWires source stream windowWidth bounded) :
    Prop :=
  ∀ (role : Inversion.Runtime.FoldPlacement.Role) (backwards : Bool)
    (value : Fin (2 ^ (w + 1))) (nontrivial : 1 < value.val)
    (environment : (Control.model services).Environment) (mode : Control.Mode),
    Circuit.HasStoreUnitaryRecordOn (fun store => (store.read source).toNat = value.val)
      (Control.code (w + 1) stream windowWidth bounded (windowPlacement w sameWires) mode
        (Scratch.code (services := services) role backwards sameWires source))
      (records role backwards mode)
      (Control.operator (w + 1) stream windowWidth bounded (windowPlacement w sameWires) mode
        (fun _ => bankExpected sameWires role backwards value nontrivial environment.quantum)
        environment) environment

/-- A complete call preserves the original input through its actual reset and tail records. -/
private def completeBankRead
    (records : BankRecords (services := services) w sameWires source stream windowWidth bounded) :
    Prop :=
  let frame := layout w sameWires bank positions placement results scratch
  let backend := children (services := services) w sameWires source
  ∀ (kind : Kind) (History : Type)
    (original : Store ctx × (services.HiddenState × History))
    (outcome : ResetOutcome (services := services) frame),
    let swapped := MeasuredUncompute.Recompute.Hybrid.nativeRecord
      (services := services) (allowAllocation := true)
      (Control.placed (w + 1) frame.window (Swap.windowProgram (w + 1)))
    let first := Call.Record.before frame backend stream windowWidth bounded
      (records .normal false .temporary) (saveRecord w sameWires) kind original.1
    let resetInput := (first.1, (original.2.1, (original.2.2, first.2)))
    let measured := frame.results.directWordRecord (oracles := .empty) (services := services)
      (resetTarget frame) frame.physical frame.sameWires (frame.words .numerator)
      (wordDistinct frame .numerator) resetInput outcome
    (Call.Record.tail frame backend stream windowWidth bounded
      (records .reuse false .normal) (records .reuse true)
      (correctionRecord w sameWires (.storage results.mask.toCStorageRef) scratch)
      swapped kind measured.1).1.read source = original.1.read source

/-- The same fixed records implement the full supported mixed-state call. -/
private def bankRecordsExecute
    (records : BankRecords (services := services) w sameWires source stream windowWidth bounded) :
    Prop :=
  let frame := layout w sameWires bank positions placement results scratch
  let backend := children (services := services) w sameWires source
  ∀ (value : Fin (2 ^ (w + 1))) (nontrivial : 1 < value.val)
    (environment : (Control.model services).Environment) (kind : Kind)
    (Reference : Register) (History : Type) [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)),
    (∀ original : Store ctx × (services.HiddenState × History),
      (0 : ℝ) < @DensityOperator.mass (Register.prod ctx.register Reference)
        (@ExecutionState.block (Store ctx × (services.HiddenState × History))
          inferInstance (Register.prod ctx.register Reference) state original) →
      (original.1.read source).toNat = value.val) →
    let swapped := MeasuredUncompute.Recompute.Hybrid.nativeRecord
      (services := services) (allowAllocation := true)
      (Control.placed (w + 1) frame.window (Swap.windowProgram (w + 1)))
    let eeaOperator := fun role backwards mode =>
      Control.operator (w + 1) stream windowWidth bounded frame.window mode
        (fun _ => bankExpected sameWires role backwards value nontrivial environment.quantum)
        environment
    let swapMatrix : Store ctx → UnitaryOperator ctx.register := fun _ =>
      (Control.placed (w + 1) frame.window (Swap.windowProgram (w + 1))).matrix
        environment.quantum
    Call.Record.ExecutesStageRecords frame backend stream windowWidth bounded
      (records .normal false .temporary) (records .reuse false .normal) (records .reuse true)
      (saveRecord w sameWires)
      (correctionRecord w sameWires (.storage results.mask.toCStorageRef) scratch) swapped
      (eeaOperator .normal false .temporary) (eeaOperator .reuse false .normal)
      (eeaOperator .reuse true) (saveOperator w sameWires · environment)
      (fun arithmetic => correctionOperator w sameWires
        (.storage results.mask.toCStorageRef) scratch arithmetic environment)
      swapMatrix environment kind Reference state

/-- The fixed child contracts instantiate the existing complete CQ composition theorem. -/
private lemma execute_bank_records
    (records : BankRecords (services := services) w sameWires source stream windowWidth bounded)
    (retained : bankRecordsRead (services := services)
      w sameWires source stream windowWidth bounded records)
    (correct : bankRecordsCorrect (services := services)
      w sameWires source stream windowWidth bounded records)
    (outputsFree : ∀ index, (results.output index).key ∉ source.storageKeys)
    (maskFree : results.mask.key ∉ source.storageKeys)
    (scratchInput : scratch.key ∉ source.storageKeys)
    (scratchMask : scratch.key ∉ (CInputRef.storage results.mask.toCStorageRef).storageKeys) :
    bankRecordsExecute (services := services) (w := w) (sameWires := sameWires)
      (bank := bank) (positions := positions) (placement := placement)
      (results := results) (scratch := scratch) (source := source)
      (stream := stream) (windowWidth := windowWidth) (bounded := bounded) records := by
  let frame := layout w sameWires bank positions placement results scratch
  let backend := children (services := services) w sameWires source
  dsimp only [bankRecordsExecute]
  intro value nontrivial environment kind Reference History historyFinite state supported
  let swapped := MeasuredUncompute.Recompute.Hybrid.nativeRecord
    (services := services) (allowAllocation := true)
    (Control.placed (w + 1) frame.window (Swap.windowProgram (w + 1)))
  let eeaOperator := fun role backwards mode =>
    Control.operator (w + 1) stream windowWidth bounded frame.window mode
      (fun _ => bankExpected sameWires role backwards value nontrivial environment.quantum)
      environment
  let swapMatrix : Store ctx → UnitaryOperator ctx.register := fun _ =>
    (Control.placed (w + 1) frame.window (Swap.windowProgram (w + 1))).matrix environment.quantum
  have swapEquation := swap_supported_record (ctx := ctx) (services := services)
    frame environment (fun store : Store ctx => (store.read source).toNat = value.val)
  exact Call.Record.code_execute_stage_records frame backend stream windowWidth bounded
    (records .normal false .temporary) (records .reuse false .normal) (records .reuse true)
    (saveRecord w sameWires)
    (correctionRecord w sameWires (.storage results.mask.toCStorageRef) scratch) swapped
    source outputsFree maskFree (retained .normal false .temporary)
    (retained .reuse false .normal) (retained .reuse true)
    (fun arithmetic store => saveRecord_read w sameWires arithmetic store source)
    (fun arithmetic store => correctionRecord_read w sameWires
      (.storage results.mask.toCStorageRef) scratch arithmetic store source scratchInput)
    (eeaOperator .normal false .temporary) (eeaOperator .reuse false .normal)
    (eeaOperator .reuse true) (saveOperator w sameWires · environment)
    (correctionOperator w sameWires (.storage results.mask.toCStorageRef) scratch · environment)
    swapMatrix (fun current => current.toNat = value.val) environment
    (correct .normal false value nontrivial environment .temporary)
    (correct .reuse false value nontrivial environment .normal)
    (fun mode => correct .reuse true value nontrivial environment mode)
    (fun arithmetic => save_supported w sameWires arithmetic _ environment)
    (fun arithmetic => correction_supported w sameWires
      (.storage results.mask.toCStorageRef) scratch arithmetic _ scratchMask environment)
    swapEquation kind Reference state supported

/-- All concrete children compose around the same measured reset and actual chronological paths. -/
lemma code_execute_bank_records
    (outputsFree : ∀ index, (results.output index).key ∉ source.storageKeys)
    (maskFree : results.mask.key ∉ source.storageKeys)
    (scratchInput : scratch.key ∉ source.storageKeys)
    (scratchMask : scratch.key ∉ (CInputRef.storage results.mask.toCStorageRef).storageKeys) :
    ∃ records : BankRecords (services := services) w sameWires source stream windowWidth bounded,
      bankRecordsRead (services := services) w sameWires source stream windowWidth bounded records ∧
      completeBankRead (services := services) (w := w) (sameWires := sameWires)
        (bank := bank) (positions := positions) (placement := placement)
        (results := results) (scratch := scratch) (source := source)
        (stream := stream) (windowWidth := windowWidth) (bounded := bounded) records ∧
      bankRecordsExecute (services := services) (w := w) (sameWires := sameWires)
        (bank := bank) (positions := positions) (placement := placement)
        (results := results) (scratch := scratch) (source := source)
        (stream := stream) (windowWidth := windowWidth) (bounded := bounded) records := by
  let frame := layout w sameWires bank positions placement results scratch
  let backend := children (services := services) w sameWires source
  obtain ⟨records, retained, correct⟩ := Scratch.controlled_bank_records (services := services)
    sameWires source (windowPlacement w sameWires) stream windowWidth bounded
  refine ⟨records, retained, ?_, ?_⟩
  · dsimp only [completeBankRead]
    intro kind History original outcome
    exact Call.Record.complete_record_read frame backend stream windowWidth bounded
      (records .normal false .temporary) (records .reuse false .normal) (records .reuse true)
      (saveRecord w sameWires)
      (correctionRecord w sameWires (.storage results.mask.toCStorageRef) scratch)
      (MeasuredUncompute.Recompute.Hybrid.nativeRecord
        (services := services) (allowAllocation := true)
        (Control.placed (w + 1) frame.window (Swap.windowProgram (w + 1))))
      source outputsFree maskFree (retained .normal false .temporary)
      (retained .reuse false .normal) (retained .reuse true)
      (fun arithmetic store => saveRecord_read w sameWires arithmetic store source)
      (fun arithmetic store => correctionRecord_read w sameWires
        (.storage results.mask.toCStorageRef) scratch arithmetic store source scratchInput)
      (fun _ => rfl) kind original outcome
  exact execute_bank_records (w := w) (services := services) (sameWires := sameWires)
    (bank := bank) (positions := positions) (placement := placement)
    (results := results) (scratch := scratch) (source := source)
    (stream := stream) (windowWidth := windowWidth) (bounded := bounded)
    records retained correct outputsFree maskFree scratchInput scratchMask

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Runtime
