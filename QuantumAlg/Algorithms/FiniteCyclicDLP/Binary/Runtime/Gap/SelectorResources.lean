/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Selector
import all QuantumAlg.Core.Execution.Time

/-! # The actual paid endpoint selector uses only classical resources -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution ClassicalRoutines

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat} (scratch : SlotScratch ctx width)
    (order zero one : CInputRef ctx (.unsignedWord (width + 1)))
    (suffix : Fin (width + 1) → CWriteRef ctx (.unsignedWord (width + 1)))
    (oneBit : CInputRef ctx (.unsignedWord 1))
    (lower upper : Fin (width + 1)) (ordered : lower < upper) (permission : Bool)

private lemma bitWord_quantumTime {input output : CShape}
    (op : ClassicalOp input output ctx ctx)
    (path : (BitWord.instruction (execution := model) op permission).Path) :
    (BitWord.instruction (execution := model) op permission).quantumTime path = 0 := rfl

private lemma bitWord_count {input output : CShape} (op : ClassicalOp input output ctx ctx)
    (event : Resource.Event model) (other : ∀ coord, event ≠ .classicalOperation coord)
    (path : (BitWord.instruction (execution := model) op permission).Path) :
    ResourcePool.count event
      ((BitWord.instruction (execution := model) op permission).resourcePool path) = 0 := by
  simp [BitWord.instruction, Circuit.resourcePool, Circuit.eventTrace, Ne.symm (other _)]

omit [BitWord.Selected model] in
private lemma seq_quantumTime_zero (first second : Circuit model ctx ctx permission)
    (left : ∀ path, first.quantumTime path = 0)
    (right : ∀ path, second.quantumTime path = 0)
    (path : (first.seq second).Path) : (first.seq second).quantumTime path = 0 :=
  (Circuit.quantumTime_seq first second path.1 path.2).trans
    (congrArg₂ Nat.add (left path.1) (right path.2))

omit [BitWord.Selected model] in
private lemma seq_count_zero (first second : Circuit model ctx ctx permission)
    (event : Resource.Event model)
    (left : ∀ path, ResourcePool.count event (first.resourcePool path) = 0)
    (right : ∀ path, ResourcePool.count event (second.resourcePool path) = 0)
    (path : (first.seq second).Path) : ResourcePool.count event
      ((first.seq second).resourcePool path) = 0 :=
  (Circuit.resourcePool_count_seq first second event path).trans
    (congrArg₂ Nat.add (left path.1) (right path.2))

private lemma constantFold_quantumTime {bits : Nat} (output : CWriteRef ctx (.unsignedWord bits))
    (digits : List Bool)
    (path : (ConstantWord.fold (model := model) output digits permission).Path) :
    (ConstantWord.fold (model := model) output digits permission).quantumTime path = 0 := by
  induction digits with
  | nil => rfl
  | cons bit digits ih =>
    refine seq_quantumTime_zero permission _ _ ?_ ih path
    cases bit <;> intro _ <;> rfl

private lemma constantFold_count {bits : Nat} (output : CWriteRef ctx (.unsignedWord bits))
    (event : Resource.Event model) (other : ∀ coord, event ≠ .classicalOperation coord)
    (digits : List Bool)
    (path : (ConstantWord.fold (model := model) output digits permission).Path) :
    ResourcePool.count event
      ((ConstantWord.fold (model := model) output digits permission).resourcePool path) = 0 := by
  induction digits with
  | nil => simp [ConstantWord.fold, Circuit.resourcePool, Circuit.eventTrace]
  | cons bit digits ih =>
    refine seq_count_zero permission _ _ event ?_ ih path
    cases bit
    · refine seq_count_zero permission _ _ event (bitWord_count permission _ event other) ?_
      intro _
      simp [Circuit.resourcePool, Circuit.eventTrace]
    · exact seq_count_zero permission _ _ event (bitWord_count permission _ event other)
        (bitWord_count permission _ event other)

/-- The actual selected gap and first flags consume zero quantum time. -/
lemma slotSelector_quantumTime
    (path : (slotSelector (model := model) scratch order zero one suffix oneBit lower upper
      ordered permission).Path) :
    (slotSelector (model := model) scratch order zero one suffix oneBit lower upper
      ordered permission).quantumTime path = 0 := by
  revert path
  unfold slotSelector selectorTail checkLowest checkGap checkRemainder suffixBit
    ConstantWord.circuit
  repeat' first
    | exact constantFold_quantumTime permission _ _
    | exact bitWord_quantumTime permission _
    | apply seq_quantumTime_zero

/-- No native quantum event or service query is issued by the actual paid selector. -/
lemma slotSelector_count
    (event : Resource.Event model) (other : ∀ coord, event ≠ .classicalOperation coord)
    (path : (slotSelector (model := model) scratch order zero one suffix oneBit lower upper
      ordered permission).Path) :
    ResourcePool.count event
      ((slotSelector (model := model) scratch order zero one suffix oneBit lower upper
        ordered permission).resourcePool path) = 0 := by
  revert path
  unfold slotSelector selectorTail checkLowest checkGap checkRemainder suffixBit
    ConstantWord.circuit
  repeat' first
    | exact constantFold_count permission _ event other _
    | exact bitWord_count permission _ event other
    | apply seq_count_zero

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
