/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Scan.Record
import all QuantumAlg.Core.Execution.Store.Read
import Init.Data.Nat.Bitwise.Lemmas

/-! # A materialized bit of a shifted order word -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat} (suffix : CWriteRef ctx (.unsignedWord width))
    (low : CWriteRef ctx (.unsignedWord 1)) (flag : CWriteRef ctx .bit)
    (one : CInputRef ctx (.unsignedWord 1))

/-- The two paid operations resize the word and store its comparison with one. -/
def suffixBit (allowAllocation : Bool := true) : Circuit model ctx ctx allowAllocation :=
  (BitWord.instruction (execution := model) (readLowBit suffix low) allowAllocation).seq
    (BitWord.instruction (execution := model) (setBitFlag (readWord low) one flag) allowAllocation)

/-- Both actual instruction outcomes are retained on the same caller Store. -/
def suffixBitRecord (store : Store ctx) (allowAllocation : Bool := true) : Store ctx ×
    (suffixBit (model := model) suffix low flag one allowAllocation).Path :=
  Circuit.sequenceStoreRecord
    (BitWord.instruction (execution := model) (readLowBit suffix low) allowAllocation)
    (BitWord.instruction (execution := model) (setBitFlag (readWord low) one flag) allowAllocation)
    (BitWord.instructionStep (execution := model) (allowAllocation := allowAllocation)
      (readLowBit suffix low))
    (BitWord.instructionStep (execution := model) (allowAllocation := allowAllocation)
      (setBitFlag (readWord low) one flag)) store

/-- The deterministic bit computation preserves every incoming quantum-reference block. -/
lemma suffixBit_execute (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (allowAllocation : Bool := true) :
    (suffixBit (model := model) suffix low flag one allowAllocation).execute
      environment Reference state =
      state.mapClassical (fun entry =>
        let result := suffixBitRecord (model := model) suffix low flag one entry.1 allowAllocation
        (result.1, (entry.2.1, (entry.2.2, result.2)))) :=
  Circuit.execute_sequenceStoreRecord
    (BitWord.instruction (execution := model) (readLowBit suffix low) allowAllocation)
    (BitWord.instruction (execution := model) (setBitFlag (readWord low) one flag)
      allowAllocation) environment
    (BitWord.instructionStep (execution := model) (allowAllocation := allowAllocation)
      (readLowBit suffix low))
    (BitWord.instructionStep (execution := model) (allowAllocation := allowAllocation)
      (setBitFlag (readWord low) one flag))
    (fun _ {_} _ current => BitWord.bitWord_instruction_execute (readLowBit suffix low)
      environment current allowAllocation)
    (fun _ {_} _ current => BitWord.bitWord_instruction_execute (setBitFlag (readWord low) one flag)
      environment current allowAllocation) Reference state

/-- A shifted order word supplies the original bit to the actual paid selector. -/
lemma suffixBit_value (store : Store ctx) (index N : Nat)
    (shifted : (store.read (readWord suffix)).toNat = N >>> index)
    (oneValue : (store.read one).toNat = 1) (oneFree : low.key ∉ one.storageKeys) :
    (((suffixBitRecord (model := model) suffix low flag one store).1).read
      (.storage flag.toCStorageRef)).toBool = N.testBit index := by
  let reduced := store.applyOp (readLowBit suffix low)
  have readOne : reduced.read one = store.read one :=
    Store.read_applyOp_of_not_mem_storageKeys store (readLowBit suffix low) one oneFree
  have readLow := readLowBit_value suffix low store
  have output := congrArg CShape.Value.toBool (Store.read_applyOp_output reduced
    (setBitFlag (readWord low) one flag))
  change ((reduced.applyOp (setBitFlag (readWord low) one flag)).read
    (.storage flag.toCStorageRef)).toBool = _
  change ((reduced.applyOp (setBitFlag (readWord low) one flag)).read
    (.storage flag.toCStorageRef)).toBool = _ at output
  rw [output]
  change decide ((reduced.read (readWord low)).toNat = (reduced.read one).toNat) = _
  rw [readOne, oneValue, readLow, shifted, Nat.shiftRight_eq_div_pow,
    Nat.testBit_eq_decide_div_mod_eq]

/-- Only the two named write destinations can change observations. -/
lemma suffixBit_preserves (store : Store ctx) {shape : CShape} (other : CInputRef ctx shape)
    (lowFree : low.key ∉ other.storageKeys) (flagFree : flag.key ∉ other.storageKeys) :
    (suffixBitRecord (model := model) suffix low flag one store).1.read other = store.read other :=
  (Store.read_applyOp_of_not_mem_storageKeys _ (setBitFlag (readWord low) one flag)
    other flagFree).trans
    (Store.read_applyOp_of_not_mem_storageKeys store (readLowBit suffix low) other lowFree)

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
