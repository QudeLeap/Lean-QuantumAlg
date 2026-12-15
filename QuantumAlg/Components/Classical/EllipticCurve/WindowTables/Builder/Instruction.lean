/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Rows
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Add.Record
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Sub.Correctness
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Batch.Store
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Rows.Read
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Coefficient.Record

/-!
# Literal arithmetic instructions of the five-table rows

This syntax names the existing paid row instructions. Its interpretation
uses the same actual shared-modulus arithmetic, stored-modulus coefficient computation
and structural vector write. The total Store interpreter records finite
word arithmetic on the preceding Store, including all operand aliases.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables

open Execution Modular.NativePower ClassicalAlgorithms.Modular

variable {kind : ProblemKind}

/-- Existing row operations with literal storage references and no semantic value parameters. -/
inductive RowInstruction (ctx : RuntimeCtx kind) (width length : Nat) where
  | add (left right : CInputRef ctx (.unsignedWord width))
      (output : CWriteRef ctx (.unsignedWord width))
  | sub (left right : CInputRef ctx (.unsignedWord width))
      (output : CWriteRef ctx (.unsignedWord width))
  | multiply (left right : CInputRef ctx (.unsignedWord width))
      (output : CWriteRef ctx (.unsignedWord width))
  | coefficient (input : CInputRef ctx (.unsignedWord width))
      (output : CWriteRef ctx (.unsignedWord width))
  | write (array : CWriteRef ctx (.fixedVector length (.unsignedWord width)))
      (index : Fin length) (input : CInputRef ctx (.unsignedWord width))

namespace RowInstruction

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {width length : Nat}

/-- The actual caller cell overwritten by one row instruction. -/
def writtenKey {ctx : RuntimeCtx kind}
    (instruction : RowInstruction ctx width length) : StorageKey :=
  match instruction with
  | .add _ _ output | .sub _ _ output | .multiply _ _ output |
      .coefficient _ output => output.key
  | .write array _ _ => array.key

/-- A row slot that does not invoke the total coefficient routine. -/
def CoefficientFree {ctx : RuntimeCtx kind}
    (instruction : RowInstruction ctx width length) : Prop :=
  match instruction with
  | .coefficient _ _ => False
  | _ => True

/-- The literal paid finite-word effect, evaluated on the actual chronological Store. -/
def update {ctx : RuntimeCtx kind} (instruction : RowInstruction ctx width length)
    (spec : ModulusSpec width) (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (store : Store ctx) : Store ctx :=
  match instruction with
  | .add left right output => store.write output
      (Field.Native.Shared.addValue (store.read left) (store.read right)
        (store.read (wordRead modulus)))
  | .sub left right output => store.write output
      (Field.Native.Shared.subValue (store.read left) (store.read right)
        (store.read (wordRead modulus)))
  | .multiply left right output => store.write output
      (multiplyValue (store.read left) (store.read right) (store.read (wordRead modulus)))
  | .coefficient input output => store.write output
      (CShape.wordOfNat width (Field.Native.coefficientResidue spec (store.read input)).val)
  | .write array index input => store.applyOp (rowWriteOp array index input)

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}

/-- Runtime row syntax depends only on the actual instruction and its stored modulus. -/
def runtimeCircuit (instruction : RowInstruction ctx width length)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1))) : Circuit model ctx ctx :=
  match instruction with
  | .add left right output => Field.Native.Shared.addIntoWord left right (wordRead modulus) output
  | .sub left right output => Field.Native.Shared.subIntoWord left right modulus output
  | .multiply left right output => scopedMultiply left right (wordRead modulus) output
  | .coefficient input output =>
      Field.Native.Shared.coefficientIntoWord input (wordRead modulus) output
  | .write array index input => BitWord.instruction (execution := model)
      (rowWriteOp array index input)

/-- Every named slot lowers to its original actual circuit, without an extra operation. -/
def circuit (instruction : RowInstruction ctx width length) (_spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1))) : Circuit model ctx ctx :=
  match instruction with
  | .add left right output => Field.Native.Shared.addIntoWord left right (wordRead modulus) output
  | .sub left right output => Field.Native.Shared.subIntoWord left right modulus output
  | .multiply left right output => scopedMultiply left right (wordRead modulus) output
  | .coefficient input output =>
      Field.Native.Shared.coefficientIntoWord input (wordRead modulus) output
  | .write array index input => BitWord.instruction (execution := model)
      (rowWriteOp array index input)

/-- The field specification never selected any instruction in the original row program. -/
lemma circuit_eq_runtimeCircuit (instruction : RowInstruction ctx width length)
    (spec : ModulusSpec width) (modulus : CWriteRef ctx (.unsignedWord (width + 1))) :
    instruction.circuit (model := model) spec modulus = instruction.runtimeCircuit modulus := rfl

/-- Actual paths and service states of each original slot, including the real XGCD slot. -/
def record (instruction : RowInstruction ctx width length) (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1))) (environment : model.Environment) :
    Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
      (instruction.circuit (model := model) spec modulus).Path :=
  match instruction with
  | .add left right output => Circuit.preserveHiddenRecord
      (Field.Native.Shared.addIntoWordStep (environment := environment)
        left right (wordRead modulus) output)
  | .sub left right output => Circuit.preserveHiddenRecord
      (Field.Native.Shared.subIntoWordStep (environment := environment) left right modulus output)
  | .multiply left right output => Circuit.preserveHiddenRecord
      (scopedMultiplyStep left right (wordRead modulus) output)
  | .coefficient input output => Field.Native.Shared.coefficientIntoWordStep
      (environment := environment) spec input (wordRead modulus) output
  | .write array index input => Circuit.preserveHiddenRecord
      (BitWord.instructionStep (execution := model) (rowWriteOp array index input))

/-- Slots without a coefficient have their finite-word update for every Store. -/
lemma record_store_of_coefficientFree (instruction : RowInstruction ctx width length)
    (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1))) (environment : model.Environment)
    (before : Store ctx × model.HiddenState) (free : instruction.CoefficientFree) :
    (instruction.record spec modulus environment before).1.1 =
      instruction.update spec modulus before.1 := by
  cases instruction with
  | add left right output =>
      exact Field.Native.Shared.sharedAddIntoWordStep_store left right (wordRead modulus)
        output before.1
  | sub left right output =>
      exact Field.Native.Shared.sharedSubIntoWordStep_store left right modulus output before.1
  | multiply left right output =>
      exact scopedMultiplyStep_store left right (wordRead modulus) output before.1
  | coefficient input output =>
      exact False.elim free
  | write array index input => rfl

/-- A represented modulus identifies the actual coefficient with the field specification. -/
lemma record_store (instruction : RowInstruction ctx width length) (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1))) (environment : model.Environment)
    (before : Store ctx × model.HiddenState)
    (represents : (before.1.read (wordRead modulus)).toNat = spec.modulus) :
    (instruction.record spec modulus environment before).1.1 =
      instruction.update spec modulus before.1 := by
  cases instruction with
  | add left right output =>
      exact Field.Native.Shared.sharedAddIntoWordStep_store left right (wordRead modulus)
        output before.1
  | sub left right output =>
      exact Field.Native.Shared.sharedSubIntoWordStep_store left right modulus output before.1
  | multiply left right output =>
      exact scopedMultiplyStep_store left right (wordRead modulus) output before.1
  | coefficient input output =>
      exact Field.Native.Shared.coefficientIntoWordStep_store spec input (wordRead modulus)
        output before.1 before.2 represents
  | write array index input => rfl

/-- Every structural read outside the actual output survives independently of modulus values. -/
lemma record_read_other (instruction : RowInstruction ctx width length) (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1))) (environment : model.Environment)
    (before : Store ctx × model.HiddenState) {shape : CShape} (observed : CInputRef ctx shape)
    (separate : instruction.writtenKey ∉ observed.storageKeys) :
    (instruction.record spec modulus environment before).1.1.read observed =
      before.1.read observed := by
  cases instruction with
  | add left right output =>
      exact (congrArg (fun store : Store ctx => store.read observed)
        (Field.Native.Shared.sharedAddIntoWordStep_store left right (wordRead modulus)
          output before.1)).trans (Store.read_write_of_not_mem_storageKeys _ _ _ observed separate)
  | sub left right output =>
      exact (congrArg (fun store : Store ctx => store.read observed)
        (Field.Native.Shared.sharedSubIntoWordStep_store left right modulus output before.1)).trans
          (Store.read_write_of_not_mem_storageKeys _ _ _ observed separate)
  | multiply left right output =>
      exact (congrArg (fun store : Store ctx => store.read observed)
        (scopedMultiplyStep_store left right (wordRead modulus) output before.1)).trans
          (Store.read_write_of_not_mem_storageKeys _ _ _ observed separate)
  | coefficient input output =>
      exact Field.Native.Shared.coefficientIntoWordStep_read_other spec input (wordRead modulus)
        output before.1 before.2 observed separate
  | write array index input =>
      exact Store.read_applyOp_of_not_mem_storageKeys _ _ observed separate

/-- The wider retained modulus cannot alias any scalar or coordinate-array output. -/
lemma record_read_modulus (instruction : RowInstruction ctx width length) (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1))) (environment : model.Environment)
    (before : Store ctx × model.HiddenState) :
    (instruction.record spec modulus environment before).1.1.read (wordRead modulus) =
      before.1.read (wordRead modulus) := by
  apply record_read_other
  cases instruction with
  | add _ _ output | sub _ _ output | multiply _ _ output | coefficient _ output =>
      change output.key ∉ [modulus.key]
      simpa only [List.mem_singleton] using Ne.symm (modulus_word_key_ne modulus output)
  | write array _ _ =>
      change array.key ∉ [modulus.key]
      simpa only [List.mem_singleton] using Ne.symm (modulus_array_key_ne modulus array)

/-- Every original quantum-reference block and prior history uses the same chronological record. -/
lemma circuit_execute (instruction : RowInstruction ctx width length) (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1))) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (instruction.circuit (model := model) spec modulus).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := instruction.record spec modulus environment (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) := by
  cases instruction with
  | add left right output =>
      exact Field.Native.Shared.sharedAddIntoWord_execute left right (wordRead modulus)
        output Reference state
  | sub left right output =>
      exact Field.Native.Shared.sharedSubIntoWord_execute left right modulus output Reference state
  | multiply left right output =>
      exact nativePower_scopedMultiply_execute left right (wordRead modulus) output Reference state
  | coefficient input output =>
      exact Field.Native.Shared.coefficientIntoWord_execute spec input (wordRead modulus)
        output Reference state
  | write array index input =>
      exact BitWord.bitWord_instruction_execute (environment := environment) (execution := model)
        (rowWriteOp array index input) state

end

end RowInstruction

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables
