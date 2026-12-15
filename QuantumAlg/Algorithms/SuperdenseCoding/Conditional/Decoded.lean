/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.ResultCell.Layer
import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.Placed
import all QuantumAlg.Core.Execution.Classical.Composition.Unitary
import all QuantumAlg.Core.Execution.Interpret.Laws

/-! # The fixed result-cell encoder followed by the original coherent decoder -/

namespace QuantumAlg.SuperdenseCoding.Execution

noncomputable section

open QuantumAlg.Execution Gate

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

private def executeDecoder (count : Nat) :
    Circuit controlledModel (context count) (context count) false :=
  .unitary (placedDecoder count)

private def decodeStoredMessage (count : Nat) :
    Circuit controlledModel (context count) (context count) false :=
  (outcomeEncodingLayer count false XOp).seq
    ((outcomeEncodingLayer count true ZOp).seq (executeDecoder count))

private def prescribed (count : Nat) (store : Store (context count)) :
    UnitaryOperator (context count).register :=
  physicalOperator count (storedBits (store.read (messageInput count)))

private def coherentRecord (count : Nat) (store : Store (context count)) :
    Store (context count) × (decodeStoredMessage count).Path :=
  let x := outcomeLayerRecord count XOp false store
  let z := outcomeLayerRecord count ZOp true x.1
  (z.1, (x.2, (z.2, ())))

/-- The borrowed message remains present after both actual classical loads. -/
private lemma coherentRecord_message (count : Nat) (store : Store (context count)) :
    (coherentRecord count store).1.read (messageInput count) = store.read (messageInput count) :=
  (loaded_read_message count true _).trans (loaded_read_message count false _)

private lemma decoded_operator (count : Nat) (environment : controlledModel.Environment)
    (store : Store (context count)) :
    ((placedDecoder count).matrix environment.quantum *
        outcomeLayerOperator count ZOp true environment
          (outcomeLayerRecord count XOp false store).1) *
      outcomeLayerOperator count XOp false environment store = prescribed count store := by
  let loaded := (outcomeLayerRecord count XOp false store).1
  let decoder := (placedDecoder count).matrix environment.quantum
  let first (input : CShape.Value (messageShape count)) :=
    selectedPhysicalProduct (aliceWires count) (controlQubits count) XOp environment
      (fun index => (storedBits input index).1)
  let last (input : CShape.Value (messageShape count)) :=
    selectedPhysicalProduct (aliceWires count) (controlQubits count) ZOp environment
      (fun index => (storedBits input index).2)
  have x : outcomeLayerOperator count XOp false environment store =
      first (store.read (messageInput count)) :=
    outcomeLayerOperator_eq count XOp false environment store
  have z : outcomeLayerOperator count ZOp true environment loaded =
      last (loaded.read (messageInput count)) :=
    outcomeLayerOperator_eq count ZOp true environment loaded
  have unchanged : loaded.read (messageInput count) = store.read (messageInput count) :=
    loaded_read_message count false store
  have layers := congrArg₂ (· * ·) (z.trans (congrArg last unchanged)) x
  have grouped := mul_assoc decoder (outcomeLayerOperator count ZOp true environment loaded)
    (outcomeLayerOperator count XOp false environment store)
  exact (grouped.trans (congrArg (fun encoder => decoder * encoder) layers)).trans
    (physical_layers_decode count (storedBits (store.read (messageInput count))) environment)

/-- Both paid selections and the decoder act on every original joint reference block. -/
private lemma decodeStoredMessage_record (count : Nat)
    (environment : controlledModel.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State (context count) Reference (controlledModel.HiddenState × History)) :
    (decodeStoredMessage count).execute environment Reference state =
      (state.applyUnitary fun entry =>
        UnitaryOperator.prodTensor (prescribed count entry.1)
          (1 : UnitaryOperator Reference)).mapClassical fun entry =>
        let final := coherentRecord count entry.1
        (final.1, (entry.2.1, (entry.2.2, final.2))) := by
  let first := outcomeEncodingLayer count false XOp
  let second := outcomeEncodingLayer count true ZOp
  let decode := executeDecoder count
  let firstRecord := outcomeLayerRecord count XOp false
  let secondRecord := outcomeLayerRecord count ZOp true
  let decoderRecord : Store (context count) → Store (context count) × decode.Path :=
    fun store => (store, ())
  let decoderOp : Store (context count) → UnitaryOperator (context count).register :=
    fun _ => (placedDecoder count).matrix environment.quantum
  let trailingRecord :=
    Circuit.sequenceStoreRecord second decode secondRecord decoderRecord
  let trailingOperator := fun store =>
    decoderOp (secondRecord store).1 * outcomeLayerOperator count ZOp true environment store
  have trailing (reference : Register) {Old : Type} [Fintype Old]
      (current : State (context count) reference (controlledModel.HiddenState × Old)) :
      (second.seq decode).execute environment reference current =
        (current.applyUnitary fun entry => UnitaryOperator.prodTensor (trailingOperator entry.1)
          (1 : UnitaryOperator reference)).mapClassical fun entry =>
            let final := trailingRecord entry.1
            (final.1, (entry.2.1, (entry.2.2, final.2))) := by
    apply Circuit.execute_sequenceStoreUnitaryRecord second decode secondRecord decoderRecord
      (outcomeLayerOperator count ZOp true environment) decoderOp environment
      (outcomeEncodingLayer_execute count ZOp true environment)
    intro reference history _ current
    exact (Circuit.execute_unitary environment current (placedDecoder count)).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)
  refine (Circuit.execute_sequenceStoreUnitaryRecord first (second.seq decode)
    firstRecord trailingRecord (outcomeLayerOperator count XOp false environment)
    trailingOperator environment (outcomeEncodingLayer_execute count XOp false environment)
    trailing Reference state).trans ?_
  simp only [trailingOperator, decoderOp, firstRecord, decoded_operator]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

end

end QuantumAlg.SuperdenseCoding.Execution
