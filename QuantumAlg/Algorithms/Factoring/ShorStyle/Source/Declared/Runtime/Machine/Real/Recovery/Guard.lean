/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery
import all QuantumAlg.Algorithms.Factoring.ShorStyle.FactorRecovery.Guard.Arithmetic
import all QuantumAlg.Algorithms.Factoring.ShorStyle.FactorRecovery.HalfOrder.GCD.Adjacent.Arithmetic
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-!
# Actual paid positive-even-order decision at the public capacity

The five real writes read the retained recovery option, its low order bit
and actual positivity. They preserve all other structural reads. Their
complete path contains the resulting Boolean decisions.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery

open Execution ClassicalRoutines

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat}

/-- Full chronological native writes of the real accepted-order decision. -/
def orderCheckStep (refs : Refs ctx width) (store : Store ctx) :
    Store ctx × (checkOrder (model := model) refs).Path :=
  let cleared := BitWord.instructionStep (execution := model) (clearWord refs.zeroOrder) store
  let even := BitWord.instructionStep (execution := model) (orderEven refs) cleared.1
  let positive := BitWord.instructionStep (execution := model) (orderPositive refs) even.1
  let combined := BitWord.instructionStep (execution := model) (orderPositiveEven refs) positive.1
  let present := BitWord.instructionStep (execution := model) (orderPresent refs) combined.1
  (present.1, (cleared.2, (even.2, (positive.2, (combined.2, present.2)))))

/-- Every original Reference entry and all five real write labels are kept by the guard. -/
lemma orderCheck_execute (refs : Refs ctx width) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (checkOrder (model := model) refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let next := orderCheckStep (model := model) refs entry.1
        (next.1, (entry.2.1, (entry.2.2, next.2)))) := by
  simp only [checkOrder, clear, Circuit.execute_seq, BitWord.bitWord_instruction_execute,
    State.mapHistory, ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- The three actual guard destinations are disjoint from the readout record. -/
structure OrderCheckSeparated {kind : ProblemKind} {localCtx : RuntimeCtx kind}
    (refs : Refs localCtx width) : Prop where
  zeroOrder : refs.zeroOrder.key ≠ refs.expandedOrder.key
  acceptedOrder : refs.accepted.key ≠ refs.expandedOrder.key
  positiveOrder : refs.upper.key ≠ refs.expandedOrder.key
  acceptedZero : refs.accepted.key ≠ refs.zeroOrder.key
  positiveAccepted : refs.upper.key ≠ refs.accepted.key

omit [BitWord.Selected model] in
private lemma cell_free {shape : CShape} (cell : CWriteRef ctx shape) (other : StorageKey)
    (different : other ≠ cell.key) : other ∉ (read cell).storageKeys :=
  fun member => different (List.mem_singleton.mp member)

/-- The real bit is true exactly for a present, positive, and even stored order. -/
lemma orderCheck_result (refs : Refs ctx width) (store : Store ctx)
    (separated : OrderCheckSeparated refs) :
    ((orderCheckStep (model := model) refs store).1.read (read refs.accepted)).toBool =
      ((decide (Even (store.read (read refs.expandedOrder)).second.toNat) &&
        decide (0 < (store.read (read refs.expandedOrder)).second.toNat)) &&
        (store.read (read refs.expandedOrder)).first.toBool) := by
  let input := read refs.expandedOrder
  let cleared := store.applyOp (clearWord refs.zeroOrder)
  let even := cleared.applyOp (orderEven refs)
  let positive := even.applyOp (orderPositive refs)
  let combined := positive.applyOp (orderPositiveEven refs)
  have clearedInput : cleared.read input = store.read input :=
    Store.read_applyOp_of_not_mem_storageKeys store (clearWord refs.zeroOrder) input
      (cell_free refs.expandedOrder _ separated.zeroOrder)
  have evenInput : even.read input = store.read input :=
    (Store.read_applyOp_of_not_mem_storageKeys cleared (orderEven refs) input
      (cell_free refs.expandedOrder _ separated.acceptedOrder)).trans clearedInput
  have positiveInput : positive.read input = store.read input :=
    (Store.read_applyOp_of_not_mem_storageKeys even (orderPositive refs) input
      (cell_free refs.expandedOrder _ separated.positiveOrder)).trans evenInput
  have combinedInput : combined.read input = store.read input :=
    (Store.read_applyOp_of_not_mem_storageKeys positive (orderPositiveEven refs) input
      (cell_free refs.expandedOrder _ separated.acceptedOrder)).trans positiveInput
  have clearedZero : (cleared.read (read refs.zeroOrder)).toNat = 0 :=
    (congrArg CShape.Value.toNat (Store.read_applyOp_output store (clearWord refs.zeroOrder))).trans
      (FactorRecovery.NativeAdjacentWord.selfXor_toNat (store.read (read refs.zeroOrder)))
  have evenZero : (even.read (read refs.zeroOrder)).toNat = 0 :=
    (congrArg CShape.Value.toNat (Store.read_applyOp_of_not_mem_storageKeys cleared
      (orderEven refs) (read refs.zeroOrder)
      (cell_free refs.zeroOrder _ separated.acceptedZero))).trans clearedZero
  have evenValue : (even.read (read refs.accepted)).toBool =
      decide (Even (store.read input).second.toNat) := by
    refine (congrArg CShape.Value.toBool (Store.read_applyOp_output cleared (orderEven refs))).trans
      ?_
    change (Resource.BitOpcode.eval .not
      ((cleared.read input).second.wordBitGet (Fin.last (2 * width)))).toBool = _
    rw [FactorRecovery.NativeFactorTail.evenOrder_eval, clearedInput]
  have positiveValue : (positive.read (read refs.upper)).toBool =
      decide (0 < (store.read input).second.toNat) := by
    refine (congrArg CShape.Value.toBool (Store.read_applyOp_output even
      (orderPositive refs))).trans ?_
    change decide ((even.read (read refs.zeroOrder)).toNat < (even.read input).second.toNat) = _
    rw [evenZero, evenInput]
  have positiveEven : (positive.read (read refs.accepted)).toBool =
      decide (Even (store.read input).second.toNat) :=
    (congrArg CShape.Value.toBool (Store.read_applyOp_of_not_mem_storageKeys even
      (orderPositive refs) (read refs.accepted)
      (cell_free refs.accepted _ separated.positiveAccepted))).trans evenValue
  have both : (combined.read (read refs.accepted)).toBool =
      (decide (Even (store.read input).second.toNat) &&
        decide (0 < (store.read input).second.toNat)) := by
    refine (congrArg CShape.Value.toBool (Store.read_applyOp_output positive
      (orderPositiveEven refs))).trans ?_
    change (Resource.BitOpcode.eval .and
      (.product (positive.read (read refs.accepted)) (positive.read (read refs.upper)))).toBool =
      _
    rw [FactorRecovery.NativeFactorTail.and_toBool, positiveEven, positiveValue]
  refine (congrArg CShape.Value.toBool (Store.read_applyOp_output combined
    (orderPresent refs))).trans ?_
  change (Resource.BitOpcode.eval .and
    (.product (combined.read (read refs.accepted)) (combined.read input).first)).toBool = _
  rw [FactorRecovery.NativeFactorTail.and_toBool, both, combinedInput]

/-- The five paid guard writes preserve any read outside the actual destinations. -/
lemma orderCheck_read_other (refs : Refs ctx width) (store : Store ctx) {shape : CShape}
    (other : CInputRef ctx shape) (zeroFree : refs.zeroOrder.key ∉ other.storageKeys)
    (acceptedFree : refs.accepted.key ∉ other.storageKeys)
    (positiveFree : refs.upper.key ∉ other.storageKeys) :
    (orderCheckStep (model := model) refs store).1.read other = store.read other := by
  let cleared := store.applyOp (clearWord refs.zeroOrder)
  let even := cleared.applyOp (orderEven refs)
  let positive := even.applyOp (orderPositive refs)
  let combined := positive.applyOp (orderPositiveEven refs)
  exact (Store.read_applyOp_of_not_mem_storageKeys combined
    (orderPresent refs) other acceptedFree).trans
    ((Store.read_applyOp_of_not_mem_storageKeys positive (orderPositiveEven refs)
      other acceptedFree).trans
      ((Store.read_applyOp_of_not_mem_storageKeys even (orderPositive refs)
        other positiveFree).trans
        ((Store.read_applyOp_of_not_mem_storageKeys cleared (orderEven refs)
          other acceptedFree).trans
          (Store.read_applyOp_of_not_mem_storageKeys store (clearWord refs.zeroOrder)
            other zeroFree))))

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery
