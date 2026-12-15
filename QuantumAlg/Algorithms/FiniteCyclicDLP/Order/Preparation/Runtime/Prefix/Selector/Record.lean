/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Prefix.Selector
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Record

/-! # Complete actual Store record of the paid prefix selectors -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat} (scratch : SlotScratch ctx width)
    (order zero : CInputRef ctx (.unsignedWord (width + 1)))
    (suffix : CWriteRef ctx (.unsignedWord (width + 1)))
    (oneBit : CInputRef ctx (.unsignedWord 1)) (index : Fin (width + 1))
    (flags : PrefixFlags ctx) (permission : Bool)

local notation "lowest" => checkLowest (model := model) (firstScratch scratch)
  order zero index permission
local notation "lowestRecord" => checkRemainderRecord (model := model)
  (firstScratch scratch) order zero (Fin.val index) (Nat.le_of_lt_succ (Fin.isLt index))
    (allowAllocation := permission)
local notation "upper" => suffixBit (model := model) suffix (SlotScratch.upperLow scratch)
  (SlotScratch.upperSet scratch) oneBit permission
local notation "upperRecord" => suffixBitRecord (model := model) suffix
  (SlotScratch.upperLow scratch) (SlotScratch.upperSet scratch) oneBit
    (allowAllocation := permission)

private def flagLeaf (line : Fin 4) : Circuit model ctx ctx permission :=
  BitWord.instruction (execution := model) (prefixBitOp scratch flags line).2 permission

private def flagLeafRecord (line : Fin 4) (store : Store ctx) :
    Store ctx × (flagLeaf (model := model) scratch flags permission line).Path :=
  BitWord.instructionStep (execution := model) (prefixBitOp scratch flags line).2 store
    permission

local notation "bitTail" => Circuit.forRange 4 (flagLeaf (model := model) scratch flags permission)
local notation "bitTailRecord" => Circuit.forRangeStoreRecord 4
  (flagLeaf (model := model) scratch flags permission)
  (flagLeafRecord (model := model) scratch flags permission)

/-- The actual prefix selector retains the comparison, the bit, and all four paid bit outputs. -/
def prefixSelectorRecord (store : Store ctx) :
    Store ctx ×
      (prefixSelector (model := model) scratch order zero suffix oneBit index flags permission).Path
      :=
  Circuit.sequenceStoreRecord lowest (Circuit.seq upper bitTail) lowestRecord
    (Circuit.sequenceStoreRecord upper bitTail upperRecord bitTailRecord) store

/-- The same program writes actual flags without altering any quantum or service block. -/
lemma prefixSelector_execute (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (prefixSelector (model := model) scratch order zero suffix oneBit index flags
      permission).execute environment Reference state = state.mapClassical (fun entry =>
        let next := prefixSelectorRecord (model := model) scratch order zero suffix oneBit
          index flags permission entry.1
        (next.1, (entry.2.1, (entry.2.2, next.2)))) := by
  refine Circuit.execute_sequenceStoreRecord lowest (Circuit.seq upper bitTail) environment
    lowestRecord (Circuit.sequenceStoreRecord upper bitTail upperRecord bitTailRecord) ?_ ?_
    Reference state
  · intro ref prior finite input
    exact checkRemainder_execute (firstScratch scratch) order zero index.val (by omega)
      environment ref input permission
  · intro ref prior finite input
    refine Circuit.execute_sequenceStoreRecord upper bitTail environment upperRecord
      bitTailRecord ?_ ?_ ref input
    · intro outer past pastFinite current
      exact suffixBit_execute suffix scratch.upperLow scratch.upperSet oneBit environment
        outer current permission
    · intro outer past pastFinite current
      exact Circuit.execute_forRangeStoreRecord 4
        (flagLeaf (model := model) scratch flags permission) environment
        (flagLeafRecord (model := model) scratch flags permission)
        (fun line _ {_} _ part => BitWord.bitWord_instruction_execute
          (prefixBitOp scratch flags line).2 environment part permission)
        outer current

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
