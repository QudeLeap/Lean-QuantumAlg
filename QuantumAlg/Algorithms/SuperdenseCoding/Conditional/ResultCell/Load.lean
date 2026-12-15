/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.ResultCell.Encoding
import all QuantumAlg.Core.Execution.Measurement.Cells.Frame
import all QuantumAlg.Core.Execution.Store.WritePrefix

/-! # Full actual load records and the storage frame of the two encoder layers -/

namespace QuantumAlg.SuperdenseCoding.Execution

open QuantumAlg.Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private def binaryCopyStep {ctx : RuntimeCtx .quantum} (input : CInputRef ctx (.finite 2))
    (output : CWriteRef ctx (.finite 2)) (store : Store ctx) :
    Store ctx × (binaryCopy input output).Path :=
  let value := store.read input
  (store.write output value, value)

private abbrev recordLoads {ctx : RuntimeCtx .quantum} {count : Nat}
    (inputs : Fin count → CInputRef ctx (.finite 2))
    (outputs : Fin count → CWriteRef ctx (.finite 2)) :=
  Circuit.forRangeStoreRecord count (fun index => binaryCopy (inputs index) (outputs index))
    (fun index => binaryCopyStep (inputs index) (outputs index))

private lemma recordLoads_store {ctx : RuntimeCtx .quantum} {count : Nat}
    (inputs : Fin count → CInputRef ctx (.finite 2))
    (outputs : Fin count → CWriteRef ctx (.finite 2))
    (separate : ∀ first second, (outputs first).key ∉ (inputs second).storageKeys)
    (store : Store ctx) :
    (recordLoads inputs outputs store).1 =
      Store.writePrefix outputs (fun index => store.read (inputs index)) store count le_rfl := by
  induction count generalizing store with
  | zero => rfl
  | succ count ih =>
      let nextStore := store.write (outputs 0) (store.read (inputs 0))
      change (recordLoads (fun index : Fin count => inputs index.succ)
        (fun index : Fin count => outputs index.succ) nextStore).1 = _
      rw [ih _ _ (fun first second => separate first.succ second.succ) nextStore,
        Store.writePrefix_all_head_tail]
      have unchanged : (fun index : Fin count => nextStore.read (inputs index.succ)) =
          fun index => store.read (inputs index.succ) := by
        funext index
        exact Store.read_write_of_not_mem_storageKeys _ _ _ _ (separate 0 index.succ)
      rw [unchanged]

private lemma recordLoads_read_of_disjoint {ctx : RuntimeCtx .quantum}
    {count : Nat} {shape : CShape}
    (inputs : Fin count → CInputRef ctx (.finite 2))
    (outputs : Fin count → CWriteRef ctx (.finite 2)) (observed : CInputRef ctx shape)
    (separate : ∀ index, (outputs index).key ∉ observed.storageKeys) (store : Store ctx) :
    (recordLoads inputs outputs store).1.read observed = store.read observed := by
  induction count generalizing store with
  | zero => rfl
  | succ count ih =>
      let nextStore := store.write (outputs 0) (store.read (inputs 0))
      change (recordLoads (fun index : Fin count => inputs index.succ)
        (fun index : Fin count => outputs index.succ) nextStore).1.read observed = _
      exact (ih _ _ (fun index => separate index.succ) nextStore).trans
        (Store.read_write_of_not_mem_storageKeys _ _ _ _ (separate 0))

private lemma encoderSlot_not_message (count : Nat) (index : Fin count) :
    (encoderSlot count index).key ∉ (messageInput count).storageKeys :=
  MeasurementCells.reference_not_mem_liftInput 2 _ (width count) (wireIndex index 0)

private def loadRecord (count : Nat) (second : Bool) (store : Store (context count)) :
    Store (context count) × (loadEncoderSlots count second).Path :=
  recordLoads (encoderSource count second) (encoderSlot count) store

private lemma loaded_read_message (count : Nat) (second : Bool) (store : Store (context count)) :
    (loadRecord count second store).1.read (messageInput count) =
      store.read (messageInput count) :=
  recordLoads_read_of_disjoint _ _ _ (encoderSlot_not_message count) store

private lemma loaded_read_slot (count : Nat) (second : Bool)
    (store : Store (context count)) (index : Fin count) :
    (loadRecord count second store).1.read (.storage (encoderSlot count index).toCStorageRef) =
      store.read (encoderSource count second index) := by
  have disjoint : ∀ first next, (encoderSlot count first).key ∉
      (encoderSource count second next).storageKeys := by
    intro first next
    cases second <;> exact encoderSlot_not_message count first
  change (recordLoads (encoderSource count second) (encoderSlot count) store).1.read _ = _
  rw [recordLoads_store _ _ disjoint]
  exact Store.read_writePrefix_all _ _ (encoderSlot_key_injective count) store index

/-- Actual copies preserve every reference block and its service state, with the recorded writes. -/
private lemma loadEncoderSlots_execute (count : Nat) (second : Bool)
    (environment : controlledModel.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State (context count) Reference (controlledModel.HiddenState × History)) :
    (loadEncoderSlots count second).execute environment Reference state =
      state.mapClassical (fun entry =>
        let loaded := loadRecord count second entry.1
        (loaded.1, (entry.2.1, (entry.2.2, loaded.2)))) := by
  refine (Circuit.execute_forRangeStoreRecord count
    (fun index => binaryCopy (encoderSource count second index) (encoderSlot count index))
    environment
    (fun index => binaryCopyStep (encoderSource count second index) (encoderSlot count index))
    (fun index reference {_} _ current =>
      (binaryCopy_execute (encoderSource count second index)
        (encoderSlot count index) environment reference current).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)) Reference state).trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

end

end QuantumAlg.SuperdenseCoding.Execution
