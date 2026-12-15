/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.Program
import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.Resources.Events
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Core.Execution.Circuit.Weighted
import all QuantumAlg.Core.Execution.Measurement.Sequence

/-! # Complete event bound for the original gates and paid encoding work -/

namespace QuantumAlg.SuperdenseCoding.Execution

noncomputable section

open QuantumAlg.Execution Gate UnitaryCircuit

private lemma sequential_pool {actualModel : ExecutionModel} {ctx : RuntimeCtx actualModel.kind}
    {allocate : Bool} (first second : Circuit actualModel ctx ctx allocate)
    (path : (first.seq second).Path) :
    (first.seq second).resourcePool path = first.resourcePool path.1 +
      second.resourcePool path.2 :=
  ResourcePool.ofList_append (first.eventTrace path.1) (second.eventTrace path.2)

private def encoderBudget (count : Nat) : ResourcePool controlledModel :=
  encodingLayerBudget count + encodingLayerBudget count

private def decodePairBudget : ResourcePool controlledModel :=
  ResourcePool.singleton (model := controlledModel) (.gate .cnot) + pauliBucket

private lemma decodePair_pool :
    decodingWord.eventCost BitWord.model .empty = decodePairBudget := by
  let hadamard := Gate.singleQubitAt blockLayout .empty HOp (0 : Fin 2) rfl
  have cnotCost : cnot.eventCost BitWord.model .empty =
      ResourcePool.singleton (model := controlledModel) (.gate .cnot) := rfl
  have hadamardCost : hadamard.eventCost BitWord.model .empty = pauliBucket := rfl
  exact congrArg₂ (· + ·) cnotCost hadamardCost

private lemma decoderWord_pool (count : Nat) :
    (decoderWord count).eventCost BitWord.model .empty = count • decodePairBudget := by
  induction count with
  | zero => rfl
  | succ count previous =>
    change (decoderWord count).eventCost BitWord.model .empty +
      (decodingWord.relabel (binarySuffixShift (width count))).eventCost BitWord.model .empty =
        (count + 1) • decodePairBudget
    rw [relabel_eventCost decodingWord (binarySuffixShift (width count)) BitWord.model .empty,
      previous, succ_nsmul, decodePair_pool]

private lemma decoder_pool (count : Nat) (path : (executeDecoder count).Path) :
    (executeDecoder count).resourcePool path = count • decodePairBudget := by
  change ResourcePool.ofList ((placedDecoder count).eventTrace BitWord.model .empty) = _
  rw [UnitaryCircuit.ofList_eventTrace_eq_eventCost (placedDecoder count) BitWord.model .empty,
    placedDecoder, unitaryOfEqualWires_cost]
  exact decoderWord_pool count

private def nativeEventBudget (count : Nat) : ResourcePool controlledModel :=
  encoderBudget count + count • decodePairBudget +
    (2 * count) • ResourcePool.singleton (model := controlledModel) (.measurement (2 : ℕ+))

/-- All paid loads, native gates and physical measurements of the actual fixed circuit. -/
private lemma nativeCode_pool (count : Nat) (path : (nativeCode count).Path) :
    (nativeCode count).resourcePool path ≤ nativeEventBudget count := by
  let x := outcomeEncodingLayer count false XOp
  let z := outcomeEncodingLayer count true ZOp
  let decode := executeDecoder count
  let measured := nativeReadouts count
  have xCost := resultCellLayer_pool count false XOp path.1.1
  have zCost := resultCellLayer_pool count true ZOp path.1.2.1
  have decoded := decoder_pool count path.1.2.2
  have exactReads : measured.resourcePool path.2 =
      width count • ResourcePool.singleton (model := controlledModel) (.measurement (2 : ℕ+)) :=
    QubitReadouts.measurement_resources (allowAllocation := false)
      (gates := AlgorithmGate.model) (oracles := .empty) (operations := BitWord.model)
      (services := .empty) (position count) (position_dimension count) (resultCell count) path.2
  have reads : measured.resourcePool path.2 =
      (2 * count) • ResourcePool.singleton (model := controlledModel) (.measurement (2 : ℕ+)) :=
    exactReads.trans (congrArg (fun n => n • ResourcePool.singleton
      (model := controlledModel) (.measurement (2 : ℕ+)))
      ((width_eq count).trans (Nat.mul_comm _ _)))
  have decodeAndZ := sequential_pool z decode path.1.2
  have allDecode := sequential_pool x (z.seq decode) path.1
  have full := sequential_pool (decodeStoredMessage count) measured path
  refine full.trans_le (add_le_add (allDecode.trans_le ?_) reads.le)
  refine (add_le_add xCost (decodeAndZ.trans_le (add_le_add zCost decoded.le))).trans_eq ?_
  exact (add_assoc _ _ _).symm

/-- The empty bank has no native quantum work. -/
private lemma empty_native_quantumTime (path : (nativeCode 0).Path) :
    (nativeCode 0).quantumTime path = 0 := by
  have bound := Circuit.depth_le_weightedCount_of_pool_le
    (nativeCode 0) Resource.Event.quantumDuration (nativeEventBudget 0) path
    (nativeCode_pool 0 path)
  have zero : ResourcePool.weightedCount Resource.Event.quantumDuration (nativeEventBudget 0) =
      0 := by
    simp [nativeEventBudget, encoderBudget, encodingLayerBudget]
  rw [zero] at bound
  exact Nat.eq_zero_of_le_zero bound

end

end QuantumAlg.SuperdenseCoding.Execution
