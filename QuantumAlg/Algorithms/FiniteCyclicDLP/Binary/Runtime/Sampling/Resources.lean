/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling
import all QuantumAlg.Core.Execution.Circuit.Size.Range
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Core.Execution.Time

/-! # Literal static allowance of the paid round selector and both stored arms -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalRoutines

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {countWidth : Nat}

private lemma selectLoad_size (cell : CWriteRef ctx (.unsignedWord countWidth))
    (bits : List Bool) :
    (ConstantWord.fold (model := model) cell bits).size = 1 + 4 * bits.length := by
  induction bits with
  | nil => rfl
  | cons bit rest ih =>
    have appendSize : (ConstantWord.append (model := model) cell bit).size = 3 := by
      cases bit <;> rfl
    change 1 + (ConstantWord.append (model := model) cell bit).size +
      (ConstantWord.fold (model := model) cell rest).size = _
    rw [appendSize, ih, List.length_cons, Nat.mul_succ]
    omega

private lemma selectedSlot_size (reads : RetryReads ctx countWidth) (slot : Nat)
    (round : Circuit model ctx ctx) :
    (selectedSlot reads slot round).size = round.size + (4 * countWidth + 6) := by
  have loader := selectLoad_size reads.slot
    (List.ofFn (ConstantWord.constantBits countWidth slot))
  rw [List.length_ofFn] at loader
  change 1 + (1 + (ConstantWord.circuit (model := model) reads.slot slot).size + 1) +
    (1 + round.size + 1) = _
  rw [show (ConstantWord.circuit (model := model) reads.slot slot).size =
      1 + 4 * countWidth from loader]
  omega

/-- The stored range charges the actual selector and both arms at every possible slot. -/
lemma selectedSampling_size_le (reads : RetryReads ctx countWidth) (capacity roundSize : Nat)
    (slotLabel : Fin capacity → Nat) (round : Fin capacity → Circuit model ctx ctx)
    (bounded : ∀ index, (round index).size ≤ roundSize) :
    (selectedSampling reads capacity slotLabel round).size ≤
      1 + capacity * (roundSize + (4 * countWidth + 7)) := by
  have range := Circuit.forRange_size_le capacity (roundSize + (4 * countWidth + 6))
    (fun index => selectedSlot reads (slotLabel index) (round index)) (by
      intro index
      rw [selectedSlot_size]
      exact Nat.add_le_add_right (bounded index) _)
  exact range.trans (le_of_eq (congrArg (fun cost => 1 + capacity * cost)
    (show roundSize + (4 * countWidth + 6) + 1 = roundSize + (4 * countWidth + 7) by omega)))

/-- The slot's actual constant load and word comparison add classical work only. -/
lemma selectSlot_quantumTime (reads : RetryReads ctx countWidth) (slot : Nat)
    (path : (selectSlot (model := model) reads slot).Path) :
    (selectSlot (model := model) reads slot).quantumTime path = 0 := by
  let loader := ConstantWord.circuit (model := model) reads.slot slot
  let comparator := BitWord.instruction (execution := model) (compareOp reads)
  have loaderTime : loader.quantumTime path.1 = 0 := by
    apply Nat.eq_zero_of_le_zero
    change loader.depth Resource.Event.quantumDuration path.1 ≤ 0
    simpa only [ConstantWord.shiftEvent, ConstantWord.incrementEvent,
      Resource.Event.quantumDuration, Nat.zero_add, Nat.mul_zero] using
      ConstantWord.constantWord_depth_le (model := model) reads.slot slot
        Resource.Event.quantumDuration path.1
  have comparatorTime : comparator.quantumTime path.2 = 0 :=
    Circuit.quantumTime_classical _ _
  exact (Circuit.quantumTime_seq loader comparator path.1 path.2).trans
    (congrArg₂ Nat.add loaderTime comparatorTime)

/-- The actual selector's native events are solely its paid classical word instructions. -/
lemma selectSlot_count_zero_of_not_classical (reads : RetryReads ctx countWidth) (slot : Nat)
    (event : Resource.Event model) (apart : ∀ coord, .classicalOperation coord ≠ event)
    (path : (selectSlot (model := model) reads slot).Path) :
    ResourcePool.count event ((selectSlot (model := model) reads slot).resourcePool path) = 0 := by
  let loader := ConstantWord.circuit (model := model) reads.slot slot
  let comparator := BitWord.instruction (execution := model) (compareOp reads)
  have loaderCount := ResourcePool.le_iff_count.mp
    (ConstantWord.constantWord_pool_le (model := model) reads.slot slot path.1) event
  have limit : ResourcePool.count event (ConstantWord.envelope model countWidth) = 0 := by
    unfold ConstantWord.envelope ConstantWord.bitEnvelope ConstantWord.shiftEvent
      ConstantWord.incrementEvent
    simp only [ResourcePool.count_scale, ResourcePool.count_add, ResourcePool.count_singleton,
      apart, ite_false, Nat.add_zero, Nat.mul_zero]
  rw [limit] at loaderCount
  have comparatorCount : ResourcePool.count event (comparator.resourcePool path.2) = 0 := by
    unfold Circuit.resourcePool comparator
    rw [BitWord.bitWord_instruction_eventTrace]
    simp only [ResourcePool.ofList_cons, ResourcePool.ofList_nil, add_zero,
      ResourcePool.count_singleton, apart, ite_false]
  have separated := Circuit.resourcePool_count_seq loader comparator event path
  rw [Nat.eq_zero_of_le_zero loaderCount, comparatorCount] at separated
  exact separated

private lemma selectedSlot_time_le (reads : RetryReads ctx countWidth) (slot : Nat)
    (round : Circuit model ctx ctx) (perRound : Nat)
    (selection : (selectSlot (model := model) reads slot).Path)
    (choice : round.Path ⊕ Unit)
    (roundBound : ∀ path, round.quantumTime path ≤ perRound) :
    (selectedSlot reads slot round).quantumTime (selection, choice) ≤
      branchCount choice * perRound := by
  refine (Circuit.quantumTime_seq (selectSlot reads slot)
    (.ifBit (activeInput reads) round (.id ctx)) selection choice).le.trans ?_
  rw [selectSlot_quantumTime, Nat.zero_add]
  cases choice with
  | inl path => exact (roundBound path).trans (by simp [branchCount])
  | inr _ => exact Nat.zero_le _

/-- Only the actual selected rounds can add quantum time. -/
lemma selectedSampling_quantumTime_le (reads : RetryReads ctx countWidth)
    (capacity perRound : Nat) (slotLabel : Fin capacity → Nat)
    (round : Fin capacity → Circuit model ctx ctx)
    (roundBound : ∀ index path, (round index).quantumTime path ≤ perRound)
    (path : (selectedSampling reads capacity slotLabel round).Path) :
    (selectedSampling reads capacity slotLabel round).quantumTime path ≤
      selectedCount reads capacity slotLabel round path * perRound := by
  induction capacity with
  | zero => exact Nat.zero_le _
  | succ capacity ih =>
    let head := selectedSlot reads (slotLabel 0) (round 0)
    let tail := selectedSampling reads capacity (fun index => slotLabel index.succ)
      (fun index => round index.succ)
    have first := selectedSlot_time_le reads (slotLabel 0) (round 0) perRound path.1.1
      path.1.2 (roundBound 0)
    have rest := ih (fun index => slotLabel index.succ) (fun index => round index.succ)
      (fun index next => roundBound index.succ next) path.2
    refine (Circuit.quantumTime_seq head tail path.1 path.2).le.trans ?_
    exact (Nat.add_le_add first rest).trans (Nat.add_mul _ _ perRound).symm.le

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
