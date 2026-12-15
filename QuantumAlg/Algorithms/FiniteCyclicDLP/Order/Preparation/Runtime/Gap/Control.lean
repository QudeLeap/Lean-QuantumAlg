/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Scan
import all QuantumAlg.Components.Classical.ConstantWord.Circuit
import all QuantumAlg.Components.Classical.Model.BitWord.Execution
import Init.Data.Nat.Bitwise.Lemmas
import Mathlib.Data.Nat.BitIndices
import Mathlib.Order.Monotone.Basic

/-! # Paid fixed-slot selectors for the original range-preparation gaps

A structural pair of positions fixes a power of two. Native remainder,
comparison and bit operations decide whether the two selected bits are
consecutive. Only that stored flag can select the slot's gate sequence.
-/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution ClassicalRoutines

noncomputable section

/-- A paid remainder of one detects the lower set bit and the empty interval. -/
lemma remainder_one_iff_gap (order first last : Nat) (ordered : first < last) :
    (order >>> first) % 2 ^ (last - first) = 1 ↔
      order.testBit first = true ∧
        ∀ between, first < between → between < last → order.testBit between = false := by
  constructor
  · intro equal
    constructor
    · have bit := congrArg (fun word => Nat.testBit word 0) equal
      simpa [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show 0 < last - first by omega]
        using bit
    · intro between past before
      have offsetLt : between - first < last - first := by omega
      have added : first + (between - first) = between := by omega
      have unequal : between - first ≠ 0 := by omega
      have bit := congrArg (fun word => Nat.testBit word (between - first)) equal
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, added] at bit
      rw [decide_eq_true offsetLt, Bool.true_and] at bit
      rw [bit, Bool.eq_false_iff]
      exact fun trueBit => unequal (Nat.testBit_one_eq_true_iff_self_eq_zero.mp trueBit)
  · rintro ⟨lowest, noInner⟩
    apply Nat.eq_of_testBit_eq
    intro offset
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases zero : offset = 0
    · subst offset
      simp [show 0 < last - first by omega, lowest]
    · have only : (1 : Nat).testBit offset = false :=
        Bool.eq_false_iff.mpr fun yes =>
          zero (Nat.testBit_one_eq_true_iff_self_eq_zero.mp yes)
      rw [only]
      by_cases inside : offset < last - first
      · have lower : first < first + offset := by omega
        have upper : first + offset < last := by omega
        simp [inside, noInner _ lower upper]
      · simp [inside]

private lemma adjacent_bits_iff (number : Nat)
    (lower upper : Fin number.bitIndices.length) (ordered : lower < upper) :
    upper.val = lower.val + 1 ↔
      ∀ index, number.bitIndices.get lower < index → index < number.bitIndices.get upper →
        number.testBit index = false := by
  have increasing : StrictMono number.bitIndices.get :=
    Nat.bitIndices_sorted.strictMono_get
  constructor
  · intro adjacent index lowerBit upperBit
    apply Bool.eq_false_iff.mpr
    intro setBit
    obtain ⟨middle, middleEq⟩ := List.mem_iff_get.mp (Nat.mem_bitIndices.mpr setBit)
    have first := increasing.lt_iff_lt.mp (show
      number.bitIndices.get lower < number.bitIndices.get middle from
      lowerBit.trans_le middleEq.ge)
    have second := increasing.lt_iff_lt.mp (show
      number.bitIndices.get middle < number.bitIndices.get upper from
      middleEq.trans_lt upperBit)
    omega
  · intro noMiddle
    by_contra different
    have middleLt : lower.val + 1 < upper.val := by omega
    let middle : Fin number.bitIndices.length := ⟨lower.val + 1, by
      have := upper.isLt
      omega⟩
    have first : lower < middle := by
      change lower.val < lower.val + 1
      omega
    have second : middle < upper := middleLt
    have inMiddle := Nat.mem_bitIndices.mp (List.get_mem number.bitIndices middle)
    rw [noMiddle _ (increasing first) (increasing second)] at inMiddle
    contradiction

/-- At actual set bits, the paid remainder check identifies exactly the original next bit. -/
lemma consecutive_remainder (order : Nat)
    (lower upper : Fin order.bitIndices.length) (ordered : lower < upper) :
    (order >>> order.bitIndices.get lower) %
        2 ^ (order.bitIndices.get upper - order.bitIndices.get lower) = 1 ↔
      upper.val = lower.val + 1 := by
  have increasing : StrictMono order.bitIndices.get := Nat.bitIndices_sorted.strictMono_get
  rw [remainder_one_iff_gap _ _ _ (increasing ordered), adjacent_bits_iff order lower upper ordered]
  exact and_iff_right (Nat.mem_bitIndices.mp (List.get_mem order.bitIndices lower))

structure GapScratch {kind : ProblemKind} (ctx : RuntimeCtx kind) (width : Nat) where
  limit : CWriteRef ctx (.unsignedWord (width + 1))
  residue : CWriteRef ctx (.unsignedWord (width + 1))
  selected : CWriteRef ctx .bit

/-- Read the result of the actual paid comparison and bit operations. -/
def gapChoice {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}
    (scratch : GapScratch ctx width) : CInputRef ctx .bit :=
  .storage scratch.selected.toCStorageRef

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat}

/-- Keep the existing unsigned remainder instruction and exact actual output word. -/
def gapRemainderOp (scratch : GapScratch ctx width)
    (input : CInputRef ctx (.unsignedWord (width + 1))) :
    ClassicalOp (.product (.unsignedWord (width + 1)) (.unsignedWord (width + 1)))
      (.unsignedWord (width + 1)) ctx ctx :=
  .wordBinary .remainder (width + 1) ctx
    (.product input (readWord scratch.limit)) scratch.residue

/-- Compare with one for adjacency or with zero for a lowest-set-bit test. -/
def gapCompareOp (scratch : GapScratch ctx width)
    (expected : CInputRef ctx (.unsignedWord (width + 1))) :
    ClassicalOp (.product (.unsignedWord (width + 1)) (.unsignedWord (width + 1))) .bit
      ctx ctx :=
  .wordBinary .equal (width + 1) ctx
    (.product (readWord scratch.residue) expected) scratch.selected

/-- Compute and observe the exact remainder by a structural power of two. -/
def checkRemainder (scratch : GapScratch ctx width)
    (input expected : CInputRef ctx (.unsignedWord (width + 1))) (exponent : Nat)
    (_fits : exponent ≤ width) (allowAllocation : Bool := true) :
    Circuit model ctx ctx allowAllocation :=
  (ConstantWord.circuit (model := model) (allowAllocation := allowAllocation)
    scratch.limit (2 ^ exponent)).seq
      ((BitWord.instruction (execution := model) (gapRemainderOp scratch input) allowAllocation).seq
        (BitWord.instruction (execution := model) (gapCompareOp scratch expected) allowAllocation))

/-- A real bit read checks the upper endpoint of this fixed slot. -/
def checkGap (scratch : GapScratch ctx width)
    (lowerSuffix one : CInputRef ctx (.unsignedWord (width + 1)))
    (upperSet : CInputRef ctx .bit) (left right : Fin (width + 1)) (ordered : left < right)
    (allowAllocation : Bool := true) : Circuit model ctx ctx allowAllocation :=
  (checkRemainder scratch lowerSuffix one (right.val - left.val) (by omega) allowAllocation).seq
    (BitWord.instruction (execution := model)
      (.bit .and ctx (.product (gapChoice scratch) upperSet) scratch.selected) allowAllocation)

/-- This comparison reads the original order when choosing the first gap. -/
def checkLowest (scratch : GapScratch ctx width)
    (order zero : CInputRef ctx (.unsignedWord (width + 1))) (index : Fin (width + 1))
    (allowAllocation : Bool := true) : Circuit model ctx ctx allowAllocation :=
  checkRemainder scratch order zero index.val (by omega) allowAllocation

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
