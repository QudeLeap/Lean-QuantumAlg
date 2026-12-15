/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.QueryShape
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Widths
import Mathlib.Data.Nat.Choose.Basic

/-! # Costs of both actual high-first schedules at arbitrary exponent width -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling

open QuantumAlg.Nat.FixedWidth.Window

variable {M : Type*} [AddCommMonoid M]

private lemma schedule_logical_sum (bits : Nat) (cost : Nat → M) :
    ((schedule bits).map (fun i => cost i.logical.val)).sum =
      2 • ∑ i : Fin (windowCount bits), cost i.val := by
  rw [schedule, List.map_map, ← Fin.sum_univ_def,
    Fin.sum_univ_add (a := windowCount bits) (b := windowCount bits), two_nsmul]
  simp only [Function.comp_apply, chronologicalIndex_first, chronologicalIndex_second]
  have reverse := Equiv.sum_comp (Chronology.logical (windowCount bits))
    (fun i => cost i.val)
  exact congrArg₂ (· + ·) reverse reverse

/-- Each stream executes all full windows and exactly one high tail if the remainder is nonzero.
The case of a single enable bit uses the cost at width one. -/
lemma schedule_width_sum (bits : Nat) (cost : Nat → M) :
    ((schedule bits).map (fun i => cost i.activeWidth)).sum =
      (2 * (bits / 16)) • cost 16 + if bits % 16 = 0 then 0 else 2 • cost (bits % 16) := by
  refine (schedule_logical_sum bits (fun i => cost (Chronology.activeWidth bits 16 i))).trans ?_
  have full :
      (∑ i : Fin (bits / 16), cost (Chronology.activeWidth bits 16 i.val)) =
        (bits / 16) • cost 16 := by
    have widths (i : Fin (bits / 16)) := Chronology.activeWidth_full i.isLt
    simp only [widths, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  unfold windowCount
  by_cases exactWidth : bits % 16 = 0
  · rw [Chronology.windowCount_of_remainder_zero exactWidth, ite_eq_left exactWidth, add_zero,
      full, two_nsmul, two_mul, add_nsmul]
  · rw [Chronology.windowCount_of_remainder_ne_zero exactWidth, ite_eq_right exactWidth,
      Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Chronology.activeWidth_tail bits 16 (by decide)]
    rw [full, two_nsmul, two_nsmul, two_mul, add_nsmul, add_add_add_comm]

/-- A query's two address groups use the actual physical result capacity. -/
def queryCost (resultWidth : Nat) (cost : Nat → Nat → M) (active : Nat) : M :=
  let low := min (active / 2) resultWidth.log2
  cost (active - 1 - low) low

/-- Charge both copies of each full window and each nonempty tail. -/
def queryTotal (bits resultWidth : Nat) (cost : Nat → Nat → M) : M :=
  let price := queryCost resultWidth cost
  (2 * (bits / 16)) • price 16 + if bits % 16 = 0 then 0 else 2 • price (bits % 16)

/-- Both capped address groups, including the empty pair on an enable-only tail, are charged
according to their actual widths. -/
lemma schedule_query_sum (bits resultWidth : Nat) (cost : Nat → Nat → M) :
    ((schedule bits).map (fun i =>
      cost (i.queryHighRemaining resultWidth) (i.queryLowWidth resultWidth))).sum =
      queryTotal bits resultWidth cost :=
  schedule_width_sum bits (queryCost resultWidth cost)

private lemma pairs_split (active start : Nat) :
    active * start + active.choose 2 + start.choose 2 = (active + start).choose 2 := by
  induction active with
  | zero => simp
  | succ active step =>
    rw [Nat.succ_mul, Nat.succ_add, Nat.choose_succ_succ active 1,
      Nat.choose_succ_succ (active + start) 1, Nat.choose_one_right, Nat.choose_one_right]
    change _ + (_ + active.choose 2) + _ = _ + (active + start).choose 2
    omega

/-- One inverse step charges all cross-window phases, all internal pairs and two single-bit
operations per active source bit. -/
def inverseCost (active start : Nat) : Nat :=
  active * start + active.choose 2 + 2 * active

private lemma inverse_step (active start : Nat) :
    inverseCost active start + (start.choose 2 + 2 * start) =
      (active + start).choose 2 + 2 * (active + start) := by
  have pairs := pairs_split active start
  unfold inverseCost
  omega

private lemma inverse_prefix (bits count : Nat) :
    (∑ i : Fin count, inverseCost (Chronology.activeWidth bits 16 i.val)
      (bits - 16 * i.val - Chronology.activeWidth bits 16 i.val)) +
      ((bits - 16 * count).choose 2 + 2 * (bits - 16 * count)) =
        bits.choose 2 + 2 * bits := by
  induction count with
  | zero => simp
  | succ count step =>
    rw [Fin.sum_univ_castSucc, add_assoc]
    simp only [Fin.val_castSucc, Fin.val_last]
    let active := Chronology.activeWidth bits 16 count
    let start := bits - 16 * count - active
    have shift : bits - 16 * (count + 1) = start := by
      unfold start active Chronology.activeWidth
      omega
    have adjacent : active + start = bits - 16 * count := by
      unfold start active Chronology.activeWidth
      omega
    have update := inverse_step active start
    rw [adjacent] at update
    rw [shift, update]
    exact step

/-- Both physical high-first inverse transforms account for every pair once per stream,
independently of the final window width. -/
lemma schedule_inverse_sum (bits : Nat) :
    ((schedule bits).map (fun i => inverseCost i.activeWidth i.start)).sum =
      2 * (bits.choose 2 + 2 * bits) := by
  refine (schedule_logical_sum bits (fun i =>
    inverseCost (Chronology.activeWidth bits 16 i)
      (bits - 16 * i - Chronology.activeWidth bits 16 i))).trans ?_
  have covered : bits - 16 * windowCount bits = 0 := by
    unfold windowCount Chronology.windowCount
    split <;> omega
  have total := inverse_prefix bits (windowCount bits)
  rw [covered, show (0 : Nat).choose 2 + 2 * 0 = 0 by decide, add_zero] at total
  rw [total, two_nsmul, two_mul (bits.choose 2 + 2 * bits)]

/-- The reset and inverse transform use the actual active source width, including the enable.
Only the middle bank depends on the two physical address groups. -/
lemma schedule_reset_query_inverse_sum (bits resultWidth : Nat) (cost : Nat → Nat → Nat) :
    ((schedule bits).map (fun i =>
      let high := i.queryHighRemaining resultWidth
      let low := i.queryLowWidth resultWidth
      high + low + 1 + (cost high low + inverseCost (high + low + 1) i.start))).sum =
        bits + bits + (queryTotal bits resultWidth cost + 2 * (bits.choose 2 + 2 * bits)) := by
  have width (i : WindowIndex bits) :
      i.queryHighRemaining resultWidth + i.queryLowWidth resultWidth + 1 = i.activeWidth :=
    (congrArg (· + 1) (i.queryAddressWidth resultWidth)).trans (windowIndex_activeWidth i)
  have resets : ((schedule bits).map WindowIndex.activeWidth).sum = bits + bits := by
    refine (schedule_logical_sum bits (Chronology.activeWidth bits 16)).trans ?_
    unfold windowCount
    rw [Chronology.activeWidth_sum bits 16 (by decide), two_nsmul]
  simp only [width, List.sum_map_add, schedule_query_sum, schedule_inverse_sum, resets]

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling
