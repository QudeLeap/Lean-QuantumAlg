/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.Program
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Path
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Parallel
import all QuantumAlg.Core.Base.UnitaryCircuit.Physical
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Execution.Measurement.Sequence
import all QuantumAlg.Core.Execution.Time

/-! # The actual Pauli selections and decoder keep four quantum layers -/

namespace QuantumAlg.SuperdenseCoding.Execution

noncomputable section

open QuantumAlg.Execution Gate Gate.ClassicalMask UnitaryCircuit

private def nativeDuration : Resource.Event controlledModel → Nat :=
  Resource.Event.quantumDuration

private lemma decoderWord_time (count : Nat) :
    DepthExpr.depthEval nativeDuration ((decoderWord count).eventDepth BitWord.model .empty)
      ≤ 2 := by
  induction count with
  | zero => exact Nat.zero_le 2
  | succ count ih =>
    change max
      (DepthExpr.depthEval nativeDuration ((decoderWord count).eventDepth BitWord.model .empty))
      (DepthExpr.depthEval nativeDuration ((decodingWord.relabel (binarySuffixShift (width count))
        ).eventDepth BitWord.model .empty)) ≤ 2
    have same := relabel_eventDepth decodingWord (binarySuffixShift (width count))
      BitWord.model .empty
    have last := (congrArg (DepthExpr.depthEval nativeDuration) same).trans_le
      (show DepthExpr.depthEval nativeDuration (decodingWord.eventDepth BitWord.model .empty) ≤ 2
        by decide)
    exact max_le ih last

private lemma decoder_time (count : Nat) (path : (executeDecoder count).Path) :
    (executeDecoder count).quantumTime path ≤ 2 := by
  change DepthExpr.depthEval nativeDuration ((placedDecoder count).eventDepth BitWord.model .empty)
    ≤ 2
  unfold placedDecoder
  rw [unitaryOfEqualWires_depth]
  exact decoderWord_time count

private lemma readouts_time (count : Nat) (path : (nativeReadouts count).Path) :
    (nativeReadouts count).quantumTime path = 0 := by
  have exactTime := Circuit.measurementSequence_depth (allowAllocation := false)
    (gates := AlgorithmGate.model) (oracles := .empty) (operations := BitWord.model)
    (classicalOracles := .empty) (readouts count) nativeDuration path
  change (Circuit.measurementSequence (allowAllocation := false) (gates := AlgorithmGate.model)
    (oracles := .empty) (operations := BitWord.model) (classicalOracles := .empty)
      (readouts count)).depth nativeDuration path = 0
  exact exactTime.trans (by simp [nativeDuration, Circuit.zEvent])

private lemma load_encoder_time (count : Nat) (second : Bool)
    (path : (loadEncoderSlots count second).Path) :
    (loadEncoderSlots count second).quantumTime path = 0 := by
  let copy := fun index : Fin count =>
    binaryCopy (encoderSource count second index) (encoderSlot count index)
  refine (Circuit.forRange_depth_eq_sum count copy Resource.Event.quantumDuration path).trans ?_
  apply Finset.sum_eq_zero
  intro index _
  exact Circuit.quantumTime_classical (model := controlledModel) (allowAllocation := false)
    (binaryCopyApplication (encoderSource count second index) (encoderSlot count index)) _

private lemma outcome_layer_time (count : Nat) (second : Bool)
    (gate : UnitaryOperator (Qubits 1)) (path : (outcomeEncodingLayer count second gate).Path) :
    (outcomeEncodingLayer count second gate).quantumTime path ≤ 1 := by
  have loaded := load_encoder_time count second path.1
  have masked := nativePartition_time (resultControlView count) (resultControlLeaves count)
    (resultControlFrame count) (resultControlCovers count) gate path.2
  change (resultCellMask count gate).quantumTime path.2 ≤ 1 at masked
  change (loadEncoderSlots count second).quantumTime path.1 +
    (resultCellMask count gate).quantumTime path.2 ≤ 1
  simpa only [loaded, Nat.zero_add] using masked

/-- Both fixed Pauli layers and the original parallel decoder take at most four units. -/
private lemma nativeCode_quantumTime_le (count : Nat) (path : (nativeCode count).Path) :
    (nativeCode count).quantumTime path ≤ 4 := by
  have x := outcome_layer_time count false XOp path.1.1
  have z := outcome_layer_time count true ZOp path.1.2.1
  have decoded := decoder_time count path.1.2.2
  have read := readouts_time count path.2
  change (outcomeEncodingLayer count false XOp).quantumTime path.1.1 +
    ((outcomeEncodingLayer count true ZOp).quantumTime path.1.2.1 +
      (executeDecoder count).quantumTime path.1.2.2) +
    (nativeReadouts count).quantumTime path.2 ≤ 4
  omega

end

end QuantumAlg.SuperdenseCoding.Execution
