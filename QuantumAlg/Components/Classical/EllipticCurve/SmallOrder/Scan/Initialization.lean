/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan
import all QuantumAlg.Components.Classical.ConstantWord.Store
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Infinity
import all QuantumAlg.Core.Execution.Classical.Composition.Record
import all QuantumAlg.Core.Execution.Store.Ext

/-!
# Actual scan initialization and its complete store

The paid word loader, Boolean clear, and infinity initializer retain their
real chronological paths. Their final store contains a zero scalar cursor,
a false match latch, and the nominal point at infinity.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model]
  {environment : model.Environment} {ctx : RuntimeCtx model.kind} {width capacity : Nat}

/-- The actual three initialization programs supply their records and intermediate stores. -/
def initializationRecord (scratch : Scratch ctx width capacity) :
    Store ctx → Store ctx × (initialization (model := model) scratch).Path :=
  Circuit.sequenceStoreRecord (ConstantWord.circuit scratch.counter 0)
    ((BitWord.instruction (clearFoundOp scratch)).seq (Add.Native.infinityInto scratch.current))
    (ConstantWord.foldStep scratch.counter (List.ofFn (ConstantWord.constantBits capacity 0)))
    (Circuit.sequenceStoreRecord (BitWord.instruction (clearFoundOp scratch))
      (Add.Native.infinityInto scratch.current)
      (BitWord.instructionStep (clearFoundOp scratch))
      (Add.Native.infinityStep (environment := environment) scratch.current))

/-- Initialization preserves every quantum-reference block and the complete incoming history. -/
lemma initialization_execute (scratch : Scratch ctx width capacity) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (initialization (model := model) scratch).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := initializationRecord (environment := environment) scratch entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  apply Circuit.execute_sequenceStoreRecord
  · intro reference history _ input
    exact ConstantWord.constantWord_fold_execute scratch.counter _ reference input
  · intro reference history _ input
    apply Circuit.execute_sequenceStoreRecord
    · intro reference history _ input
      exact BitWord.bitWord_instruction_execute (clearFoundOp scratch) environment input
    · intro reference history _ input
      exact Add.Native.infinityInto_execute scratch.current reference input

omit [BitWord.Selected model] in
private lemma clearFound_store (scratch : Scratch ctx width capacity) (store : Store ctx) :
    store.applyOp (clearFoundOp scratch) = store.write scratch.found (.bit false) := by
  have selfXor (value : CShape.Value .bit) :
      Resource.BitOpcode.eval .xor (.product value value) = .bit false := by
    cases value with
    | bit value => cases value <;> rfl
  exact congrArg (store.write scratch.found) (selfXor (store.read (read scratch.found)))

/-- The complete returned store is exactly the three initialization writes. -/
lemma initializationRecord_store (scratch : Scratch ctx width capacity) (store : Store ctx) :
    (initializationRecord (environment := environment) scratch store).1 =
      ((store.write scratch.counter (CShape.wordOfNat capacity 0)).write scratch.found
        (.bit false)).write scratch.current (.ellipticCurvePoint true 0 0) := by
  change (Add.Native.infinityStep (environment := environment) scratch.current
    ((ConstantWord.foldStep (model := model) scratch.counter
      (List.ofFn (ConstantWord.constantBits capacity 0)) store).1.applyOp
        (clearFoundOp scratch))).1 = _
  rw [Add.Native.infinityStep_store, clearFound_store, ConstantWord.constantWord_fold_store]

omit [BitWord.Selected model] in
private lemma different_shape_keys {firstShape secondShape : CShape}
    (first : CWriteRef ctx firstShape) (second : CWriteRef ctx secondShape)
    (different : firstShape ≠ secondShape) : first.key ≠ second.key := by
  intro same
  exact different (CStorageRef.storageRef_shape_eq_of_key first.toCStorageRef
    second.toCStorageRef same)

/-- The actual final point cell represents infinity for any accepted curve. -/
lemma initializationRecord_point (spec : ClassicalAlgorithms.EllipticCurve.CurveSpec width)
    (scratch : Scratch ctx width capacity) (store : Store ctx) :
    PointRepresents spec
      ((initializationRecord (environment := environment) scratch store).1.read
        (read scratch.current)) 0 := by
  rw [initializationRecord_store]
  simpa [read, Store.read_write_same, encodePoint, encodeCode,
    ClassicalAlgorithms.EllipticCurve.Code.infinity, ClassicalAlgorithms.wordOfNat] using
    encodePoint_represents spec 0

/-- Point initialization cannot overwrite the independently shaped Boolean match latch. -/
lemma initializationRecord_found (scratch : Scratch ctx width capacity) (store : Store ctx) :
    (initializationRecord (environment := environment) scratch store).1.read (read scratch.found) =
      .bit false := by
  rw [initializationRecord_store]
  exact (Store.read_write_other _ scratch.current scratch.found.toCStorageRef _
    (different_shape_keys scratch.current scratch.found (by intro same; cases same))).trans
      (Store.read_write_same _ scratch.found _)

/-- The actual scan cursor is zero before the first comparison, also at zero bit capacity. -/
lemma initializationRecord_counter (scratch : Scratch ctx width capacity) (store : Store ctx) :
    (initializationRecord (environment := environment) scratch store).1.read
      (read scratch.counter) = CShape.wordOfNat capacity 0 := by
  rw [initializationRecord_store]
  refine (Store.read_write_other _ scratch.current scratch.counter.toCStorageRef _
    (different_shape_keys scratch.current scratch.counter (by intro same; cases same))).trans ?_
  exact (Store.read_write_other _ scratch.found scratch.counter.toCStorageRef _
    (different_shape_keys scratch.found scratch.counter (by intro same; cases same))).trans
      (Store.read_write_same _ scratch.counter _)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan
