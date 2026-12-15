/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Widths
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Components.Classical.ConstantWord.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Time
import Mathlib.Tactic

/-!
# Charged controller comparisons and prime accumulation

The same path's duration counts the native word instructions, including
constant loading. The constant loader clears the target with a charged
exclusive-or and then emits only the significant constant bits. The budget
therefore scales with constant size even when power words are wide.
-/

namespace QuantumAlg.FiniteCyclicDLP.Binary.RetryController

open Execution ClassicalRoutines
open scoped BigOperators

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width phaseWidth : Nat}

/-- A bound for the significant bits of every compile-selected constant. -/
def literalBits (width phaseWidth : Nat) : Nat :=
  max (2 * phaseWidth + 3) (Nat.size (2 * width))

/-- Width-only bound on controller native operations along a path. -/
def operationLimit (width phaseWidth : Nat) : Nat :=
  let literal := 1 + 2 * literalBits width phaseWidth
  4 + 6 * literal + (2 * width + 1) * (literal + 5) + 5 * retryCapacity width

private lemma seed_size_le (width phaseWidth : Nat) :
    (4 * (2 ^ phaseWidth) ^ 2).size ≤ literalBits width phaseWidth := by
  have power : 4 * (2 ^ phaseWidth) ^ 2 = 2 ^ (2 * phaseWidth + 2) := by
    rw [← pow_mul, pow_add, Nat.mul_comm phaseWidth 2]
    ring
  rw [power, Nat.size_pow, Nat.add_assoc]
  exact le_max_left _ _

private lemma three_size_le (width phaseWidth : Nat) :
    Nat.size 3 ≤ literalBits width phaseWidth :=
  (by decide : Nat.size 3 ≤ 3).trans (le_trans (by omega) (le_max_left _ _))

private lemma one_size_le (width phaseWidth : Nat) :
    Nat.size 1 ≤ literalBits width phaseWidth :=
  (by decide : Nat.size 1 ≤ Nat.size 3).trans (three_size_le width phaseWidth)

private lemma primeCount_le (width : Nat) : (smallPrimes width).length ≤ 2 * width + 1 := by
  exact (List.length_filter_le _ _).trans_eq List.length_range

variable {duration : Resource.Event model → Nat} {cost : Nat}

private lemma load_depth_le (bounded : ∀ coordinate,
      duration (.classicalOperation coordinate) ≤ cost)
    {bits : Nat} (out : CWriteRef ctx (.unsignedWord bits)) (value : Nat)
    (path : (load (model := model) out value).Path) :
    (load (model := model) out value).depth duration path ≤
      (1 + 2 * value.size) * cost := by
  change (binary (model := model) .bitXor out out out).depth duration path.1 +
    (ConstantWord.fold (model := model) out
      (List.ofFn (ConstantWord.constantBits value.size value))).depth duration path.2 ≤ _
  have clear : (binary (model := model) .bitXor out out out).depth duration path.1 ≤ cost := by
    unfold binary
    rw [BitWord.bitWord_instruction_depth]
    exact bounded _
  have rest := ConstantWord.constantWord_fold_depth_le out
    (List.ofFn (ConstantWord.constantBits value.size value)) duration path.2
  rw [List.length_ofFn] at rest
  have bitsCost : duration (ConstantWord.shiftEvent model bits) +
      duration (ConstantWord.incrementEvent model bits) ≤ 2 * cost := by
    exact (add_le_add (bounded _) (bounded _)).trans_eq (by omega)
  exact (add_le_add clear (rest.trans (Nat.mul_le_mul_left _ bitsCost))).trans_eq (by ring)

private lemma load_depth_le_literal (bounded : ∀ coordinate,
      duration (.classicalOperation coordinate) ≤ cost)
    {bits value bound : Nat} (out : CWriteRef ctx (.unsignedWord bits))
    (fits : value.size ≤ bound) (path : (load (model := model) out value).Path) :
    (load (model := model) out value).depth duration path ≤ (1 + 2 * bound) * cost :=
  (load_depth_le bounded out value path).trans (Nat.mul_le_mul_right _ (by omega))

private lemma primeRound_depth_le (bounded : ∀ coordinate,
      duration (.classicalOperation coordinate) ≤ cost)
    (frame : Frame ctx width phaseWidth) {prime : Nat} (primeLe : prime ≤ 2 * width)
    (path : (primeRound (model := model) frame prime).Path) :
    (primeRound (model := model) frame prime).depth duration path ≤
      (1 + 2 * literalBits width phaseWidth + 5) * cost := by
  have literalFit : prime.size ≤ literalBits width phaseWidth :=
    (Nat.size_le_size primeLe).trans (le_max_right _ _)
  have loadBound := load_depth_le_literal bounded frame.prime literalFit path.1
  let rest := path.2
  let branch := rest.2.2
  have remBound : (binary (model := model) .remainder frame.loadedOrder frame.prime
      frame.scratch).depth duration rest.1 ≤ cost := by
    unfold binary
    rw [BitWord.bitWord_instruction_depth]
    exact bounded _
  have equalBound : (binary (model := model) .equal frame.scratch frame.zero
      frame.running).depth duration rest.2.1 ≤ cost := by
    unfold binary
    rw [BitWord.bitWord_instruction_depth]
    exact bounded _
  have branchBound : (Circuit.ifBit (read frame.running) (primeUpdate (model := model) frame)
      (.id ctx)).depth duration branch ≤ 3 * cost := by
    cases branch with
    | inl active =>
        change (primeUpdate (model := model) frame).depth duration active ≤ _
        simp only [primeUpdate, binary, unary]
        exact (add_le_add (bounded _) (add_le_add (bounded _) (bounded _))).trans_eq (by omega)
    | inr _ => exact Nat.zero_le _
  simp only [primeRound]
  have charged : (1 + 2 * literalBits width phaseWidth) * cost + (cost + (cost + 3 * cost)) =
      (1 + 2 * literalBits width phaseWidth + 5) * cost := by ring
  exact (add_le_add loadBound (add_le_add remBound (add_le_add equalBound branchBound))).trans_eq
    charged

private lemma scanPrimes_depth_le (bounded : ∀ coordinate,
      duration (.classicalOperation coordinate) ≤ cost)
    (frame : Frame ctx width phaseWidth) (primes : List Nat)
    (primeLe : ∀ p ∈ primes, p ≤ 2 * width)
    (path : (scanPrimes (model := model) frame primes).Path) :
    (scanPrimes (model := model) frame primes).depth duration path ≤
      (primes.length * (1 + 2 * literalBits width phaseWidth + 5)) * cost := by
  induction primes with
  | nil => simp [scanPrimes, Circuit.depth, Circuit.eventDepth]
  | cons prime rest ih =>
      have first := primeRound_depth_le bounded frame (primeLe prime (by simp)) path.1
      have later := ih (fun p member => primeLe p (by simp [member])) path.2
      simp only [scanPrimes, List.length_cons]
      exact (add_le_add first later).trans_eq (by ring)

private lemma retryRound_depth_le (bounded : ∀ coordinate,
      duration (.classicalOperation coordinate) ≤ cost)
    (frame : Frame ctx width phaseWidth) (path : (retryRound (model := model) frame).Path) :
    (retryRound (model := model) frame).depth duration path ≤ 5 * cost := by
  cases path with
  | inr _ => exact Nat.zero_le _
  | inl path =>
      rcases path with ⟨scalePath, comparePath, updatePath⟩
      cases updatePath with
      | inl active =>
          change _ + (_ + (advance (model := model) frame).depth duration active) ≤ _
          simp only [advance, binary, unary]
          exact (add_le_add (bounded _) (add_le_add (bounded _)
            (add_le_add (bounded _) (add_le_add (bounded _) (bounded _))))).trans_eq (by omega)
      | inr _ =>
          change (binary (model := model) .mulLow frame.three frame.missPower
            frame.scratch).depth duration scalePath +
            (binary (model := model) .lessThan frame.denominatorPower frame.scratch
              frame.running).depth duration comparePath + 0 ≤ _
          simp only [binary, Nat.add_zero]
          exact (add_le_add (bounded _) (bounded _)).trans (by omega)

private lemma fraction_depth_le (bounded : ∀ coordinate,
      duration (.classicalOperation coordinate) ≤ cost)
    (order : CInputRef ctx (.unsignedWord (width + 1))) (frame : Frame ctx width phaseWidth)
    (path : (fraction (model := model) order frame).Path) :
    (fraction (model := model) order frame).depth duration path ≤
      (2 + 2 * (1 + 2 * literalBits width phaseWidth) +
        (2 * width + 1) * (1 + 2 * literalBits width phaseWidth + 5)) * cost := by
  have zeroFit : Nat.size 0 ≤ literalBits width phaseWidth := by simp
  have seed := load_depth_le_literal bounded frame.denominator
    (seed_size_le width phaseWidth) path.2.2.1
  have zero := load_depth_le_literal bounded frame.zero zeroFit path.2.2.2.1
  have scan := scanPrimes_depth_le bounded frame (smallPrimes width)
    (fun _ member => (mem_smallPrimes.mp member).1) path.2.2.2.2
  have scanMax := scan.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (primeCount_le width)))
  simp only [fraction, binary]
  exact (add_le_add (bounded _) (add_le_add (bounded _) (add_le_add seed
    (add_le_add zero scanMax)))).trans_eq (by ring)

private lemma powersStart_depth_le (bounded : ∀ coordinate,
      duration (.classicalOperation coordinate) ≤ cost)
    (frame : Frame ctx width phaseWidth) (path : (powersStart (model := model) frame).Path) :
    (powersStart (model := model) frame).depth duration path ≤
      (2 + 4 * (1 + 2 * literalBits width phaseWidth)) * cost := by
  have threeFit := three_size_le width phaseWidth
  have oneFit := one_size_le width phaseWidth
  have zeroFit : Nat.size 0 ≤ literalBits width phaseWidth := by simp
  have three := load_depth_le_literal bounded frame.three threeFit path.2.1
  have miss := load_depth_le_literal bounded frame.missPower oneFit path.2.2.1
  have den := load_depth_le_literal bounded frame.denominatorPower oneFit path.2.2.2.1
  have cursor := load_depth_le_literal bounded frame.count zeroFit path.2.2.2.2.1
  simp only [powersStart, binary]
  exact (add_le_add (bounded _) (add_le_add three (add_le_add miss
    (add_le_add den (add_le_add cursor (bounded _)))))).trans_eq (by ring)

/-- The full runtime controller pays the native classical durations for its
actual path. Every visited retry-round body has the same conservative allowance. -/
lemma into_depth_le (bounded : ∀ coordinate, duration (.classicalOperation coordinate) ≤ cost)
    (order : CInputRef ctx (.unsignedWord (width + 1))) (frame : Frame ctx width phaseWidth)
    (path : (into (model := model) order frame).Path) :
    (into (model := model) order frame).depth duration path ≤
      operationLimit width phaseWidth * cost := by
  have repeatBound : (Circuit.iterate (retryCapacity width)
      (retryRound (model := model) frame)).depth duration path.2.2 ≤
        (5 * retryCapacity width) * cost := by
    simp only [Circuit.depth, Circuit.eventDepth, DepthExpr.depthEval_indexedProduct,
      DepthExpr.depthEval_id, Nat.zero_add]
    calc
      _ ≤ ∑ _index : Fin (retryCapacity width), 5 * cost :=
        Finset.sum_le_sum fun index _ => retryRound_depth_le bounded frame (path.2.2 index)
      _ = _ := by simp [Finset.sum_const, Nat.mul_left_comm, Nat.mul_assoc]
  simp only [into]
  exact (add_le_add (fraction_depth_le bounded order frame path.1)
    (add_le_add (powersStart_depth_le bounded frame path.2.1) repeatBound)).trans_eq (by
      unfold operationLimit
      ring)

/-- Every native event of the controller is classical and consumes zero
quantum time in the same execution even when hosted in the quantum model. -/
lemma into_quantumTime (order : CInputRef ctx (.unsignedWord (width + 1)))
    (frame : Frame ctx width phaseWidth) (path : (into (model := model) order frame).Path) :
    (into (model := model) order frame).quantumTime path = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa only [Circuit.quantumTime, Nat.mul_zero] using
    into_depth_le (duration := Resource.Event.quantumDuration) (cost := 0)
      (by simp) order frame path

/-- Stored syntax counts every fixed branch and the single stored retry body. -/
def codeSizeLimit (width phaseWidth : Nat) : Nat :=
  let literal := 4 * literalBits width phaseWidth + 3
  30 + 6 * literal + (2 * width + 1) * (13 + literal)

private lemma load_size_le {bits value bound : Nat}
    (out : CWriteRef ctx (.unsignedWord bits)) (fits : value.size ≤ bound) :
    (load (model := model) out value).size ≤ 4 * bound + 3 := by
  simp only [load, Circuit.circuit_seq_size, binary, BitWord.instruction,
    Circuit.circuit_classical_size, ConstantWord.constantWord_fold_size, List.length_ofFn]
  omega

private lemma primeRound_size_le (frame : Frame ctx width phaseWidth)
    {prime : Nat} (primeLe : prime ≤ 2 * width) :
    (primeRound (model := model) frame prime).size ≤
      12 + (4 * literalBits width phaseWidth + 3) := by
  have fitted : prime.size ≤ literalBits width phaseWidth :=
    (Nat.size_le_size primeLe).trans (le_max_right _ _)
  have size := load_size_le (model := model) frame.prime fitted
  simp only [primeRound, primeUpdate, Circuit.circuit_seq_size, Circuit.circuit_ifBit_size,
    Circuit.circuit_id_size, binary, unary, BitWord.instruction, Circuit.circuit_classical_size]
  omega

private lemma scanPrimes_size_le (frame : Frame ctx width phaseWidth)
    (primes : List Nat) (primeLe : ∀ p ∈ primes, p ≤ 2 * width) :
    (scanPrimes (model := model) frame primes).size ≤
      1 + primes.length * (13 + (4 * literalBits width phaseWidth + 3)) := by
  induction primes with
  | nil => simp [scanPrimes, Circuit.circuit_id_size]
  | cons prime rest ih =>
      have first := primeRound_size_le frame (primeLe prime (by simp))
      have later := ih (fun p member => primeLe p (by simp [member]))
      simp only [scanPrimes, Circuit.circuit_seq_size, List.length_cons]
      rw [Nat.succ_mul]
      omega

private lemma fraction_size_le (order : CInputRef ctx (.unsignedWord (width + 1)))
    (frame : Frame ctx width phaseWidth) :
    (fraction (model := model) order frame).size ≤
      7 + 2 * (4 * literalBits width phaseWidth + 3) +
        (2 * width + 1) * (13 + (4 * literalBits width phaseWidth + 3)) := by
  have seed := load_size_le (model := model) frame.denominator (seed_size_le width phaseWidth)
  have zero := load_size_le (model := model) frame.zero (value := 0)
    (by simp : Nat.size 0 ≤ literalBits width phaseWidth)
  have scan := scanPrimes_size_le (model := model) frame (smallPrimes width)
    (fun _ member => (mem_smallPrimes.mp member).1)
  have scanMax := scan.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (primeCount_le width)) _)
  simp only [fraction, Circuit.circuit_seq_size, binary, BitWord.instruction,
    Circuit.circuit_classical_size]
  omega

private lemma powersStart_size_le (frame : Frame ctx width phaseWidth) :
    (powersStart (model := model) frame).size ≤ 7 + 4 * (4 * literalBits width phaseWidth + 3) := by
  have three := load_size_le (model := model) frame.three (three_size_le width phaseWidth)
  have miss := load_size_le (model := model) frame.missPower (one_size_le width phaseWidth)
  have denominator := load_size_le (model := model) frame.denominatorPower
    (one_size_le width phaseWidth)
  have zero := load_size_le (model := model) frame.count (value := 0)
    (by simp : Nat.size 0 ≤ literalBits width phaseWidth)
  simp only [powersStart, Circuit.circuit_seq_size, binary, BitWord.instruction,
    Circuit.circuit_classical_size]
  omega

/-- The actual controller AST has the declared width-only syntax bound. -/
lemma into_size_le (order : CInputRef ctx (.unsignedWord (width + 1)))
    (frame : Frame ctx width phaseWidth) :
    (into (model := model) order frame).size ≤ codeSizeLimit width phaseWidth := by
  have first := fraction_size_le (model := model) order frame
  have second := powersStart_size_le (model := model) frame
  simp only [into, codeSizeLimit, retryRound, compare, advance, Circuit.circuit_seq_size,
    Circuit.circuit_iterate_size, Circuit.circuit_ifBit_size, Circuit.circuit_id_size, binary,
    unary, BitWord.instruction, Circuit.circuit_classical_size]
  omega

end

end QuantumAlg.FiniteCyclicDLP.Binary.RetryController
