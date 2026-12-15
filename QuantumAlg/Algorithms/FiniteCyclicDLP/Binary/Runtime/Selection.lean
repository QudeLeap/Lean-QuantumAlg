/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling
import all QuantumAlg.Components.Classical.ConstantWord.Semantics
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-! # The actual comparator stores precisely whether this retry slot is active -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalRoutines

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {countWidth : Nat} (reads : RetryReads ctx countWidth)

private def slotBits (slot : Nat) : List Bool :=
  List.ofFn (ConstantWord.constantBits countWidth slot)

/-- The comparison register and complete native path derive from the actual caller Store. -/
def selectSlotRecord (slot : Nat) (store : Store ctx) :
    Store ctx × (selectSlot (model := model) reads slot).Path :=
  Circuit.sequenceStoreRecord (ConstantWord.circuit (model := model) reads.slot slot)
    (BitWord.instruction (execution := model) (compareOp reads))
    (ConstantWord.foldStep reads.slot (slotBits (countWidth := countWidth) slot))
    (BitWord.instructionStep (compareOp reads)) store

lemma selectSlot_actual (slot : Nat) (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (selectSlot (model := model) reads slot).execute environment Reference state =
      state.mapClassical (fun entry =>
        let next := selectSlotRecord (model := model) reads slot entry.1
        (next.1, (entry.2.1, (entry.2.2, next.2)))) := by
  apply Circuit.execute_sequenceStoreRecord
  · intro Ref H finite input
    exact ConstantWord.constantWord_fold_execute reads.slot _ Ref input
  · intro Ref H finite input
    exact BitWord.bitWord_instruction_execute (compareOp reads) environment input

variable (slot : Nat) (store : Store ctx)

private def loaded : Store ctx :=
  (ConstantWord.foldStep (model := model) reads.slot
    (slotBits (countWidth := countWidth) slot) store).1

private lemma loaded_count :
    (loaded (model := model) reads slot store).read reads.count = store.read reads.count :=
  ConstantWord.constantWord_fold_read_other reads.slot _ reads.count reads.slot_distinct store

/-- Stores supported by the paid comparison retain the original retry-count value. -/
lemma selectSlotRecord_count :
    (selectSlotRecord (model := model) reads slot store).1.read reads.count =
      store.read reads.count := by
  change ((loaded (model := model) reads slot store).applyOp (compareOp reads)).read
    reads.count = _
  exact (Store.read_applyOp_of_not_mem_storageKeys _ (compareOp reads) reads.count
    reads.active_distinct).trans (loaded_count (model := model) reads slot store)

/-- There is no free selection of a count-specific program. The actual native less-than result
sets this slot active exactly when its public index is below the stored count. -/
lemma selectSlotRecord_active (fits : slot < 2 ^ countWidth) :
    (selectSlotRecord (model := model) reads slot store).1.read (activeInput reads) =
      .bit (decide (slot < (store.read reads.count).toNat)) := by
  let before := loaded (model := model) reads slot store
  change (before.applyOp (compareOp reads)).read (activeInput reads) = _
  have written := Store.read_applyOp_output before (compareOp reads)
  change (before.applyOp (compareOp reads)).read (activeInput reads) =
    CShape.Value.bit (decide ((before.read (ConstantWord.targetRead reads.slot)).toNat <
      (before.read reads.count).toNat)) at written
  refine written.trans ?_
  have label := ConstantWord.constantWord_read (model := model) reads.slot slot store
  rw [Nat.mod_eq_of_lt fits] at label
  exact congrArg CShape.Value.bit (congrArg₂ (fun a b : Nat => decide (a < b))
    label (congrArg CShape.Value.toNat (loaded_count (model := model) reads slot store)))

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
