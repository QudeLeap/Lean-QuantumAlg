/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Run
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Size.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Costs
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Size

/-! # Independently count the two order branches and every stored retry -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime

open Execution EncodedBit
open PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Sampling Query.Sparse.Source

noncomputable section

private lemma add_stored_step {used step rest tail : Nat}
    (head : used ≤ step) (remaining : rest ≤ 1 + tail) :
    1 + used + rest ≤ 1 + (1 + step + tail) := by omega

private lemma sequence_size_le {total : Nat} {ctx : RuntimeCtx .quantum}
    (window : WindowIndex total → Circuit model ctx ctx)
    (limit : WindowIndex total → Nat) (bounded : ∀ i, (window i).size ≤ limit i)
    (indices : List (WindowIndex total)) :
    (sequenceCode window indices).size ≤ 1 + (indices.map (fun i => 1 + limit i)).sum := by
  induction indices with
  | nil => exact Nat.le_refl 1
  | cons i rest ih =>
    have size := Circuit.circuit_seq_size (window i) (sequenceCode window rest)
    have bound := add_stored_step (bounded i) ih
    rw [List.map_cons, List.sum_cons]
    exact size.le.trans bound

variable (F : Field) (s : Nat)

private def storedWindow (high low : Nat) : Nat :=
  1 + measuredWindowSize F.params F.within F.odd F.nontrivial (s + 4) high low

/-- There is one final identity and one sequence node per measured window. -/
def scheduleSize : Nat :=
  1 + queryTotal (s + 4) F.w (storedWindow F s)

private lemma schedule_size_le {ctx : RuntimeCtx .quantum}
    (window : WindowIndex (s + 4) → Circuit model ctx ctx)
    (bounded : ∀ i, (window i).size ≤ indexedSize F.params F.within F.odd F.nontrivial i) :
    (sequenceCode window (schedule (s + 4))).size ≤ scheduleSize F s :=
  (sequence_size_le window (indexedSize F.params F.within F.odd F.nontrivial) bounded
    (schedule (s + 4))).trans_eq (congrArg (fun n => 1 + n)
      (schedule_query_sum (s + 4) F.w (storedWindow F s)))

private def positiveSize (later : Nat) :=
  let windows := scheduleSize F s
  let opening := scopedOpeningSize F.w s windows
  let pending := scopedPendingSize F.w s windows
  scopedTotalSize F.w opening later pending

private lemma retry_size_mono (w s later a b windows : Nat) (ha : a ≤ windows) (hb : b ≤ windows) :
    scopedTotalSize w (scopedOpeningSize w s a) later (scopedPendingSize w s b) ≤
      scopedTotalSize w (scopedOpeningSize w s windows) later (scopedPendingSize w s windows) := by
  have first : scopedOpeningSize w s a ≤ scopedOpeningSize w s windows := by
    unfold scopedOpeningSize
    omega
  have next : scopedPendingSize w s b ≤ scopedPendingSize w s windows := by
    unfold scopedPendingSize
    omega
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left first 3)
    (Nat.mul_le_mul_left later (Nat.add_le_add_right next 3))) _

private lemma positive_size_le (later : Nat) :
    let code := scopedPositiveRetry (pre F s) F.w s (empty F s) F.params F.within F.odd
      F.nontrivial .empty (Reflection.Sparse.fastProgram F.params F.within) (source F s) later
    code.code.size ≤ positiveSize F s later := by
  have first := schedule_size_le F s _
    (opening_window_size F.params F.within F.odd F.nontrivial (pre F s) s (empty F s) .empty)
  have next := schedule_size_le F s _
    (later_window_size F.params F.within F.odd F.nontrivial (pre F s) s (empty F s) .empty)
  have measured := positive_run_static_size (pre F s) F.w s (empty F s) F.params F.within F.odd
    F.nontrivial .empty (Reflection.Sparse.fastProgram F.params F.within) (source F s) later
  exact Nat.le_trans measured (retry_size_mono F.w s later _ _ _ first next)

/-- Zero retains a single empty cell. A positive count stores both tails of the selector. -/
def staticSize : Nat → Nat
  | 0 => 1
  | later + 1 => positiveSize F s later + (4 * (s + 4) + 24) + 1

lemma static_size_le (rounds : Nat) : (run F s rounds).code.size ≤ staticSize F s rounds := by
  cases rounds with
  | zero => exact Nat.le_refl _
  | succ later =>
    have split := hybrid_positive_static_size (pre F s) F.w s (empty F s) F.params F.within F.odd
      F.nontrivial .empty (Reflection.Sparse.fastProgram F.params F.within) (source F s) later
    exact split.le.trans
      (Nat.add_le_add_right (Nat.add_le_add_right (positive_size_le F s later) _) 1)

end

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime
