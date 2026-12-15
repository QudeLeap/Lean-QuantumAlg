/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.NonGate.Reload
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.NonGate.Windows
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Run
import all QuantumAlg.Components.GateModel.Algorithm.Resources.NonGate.Retry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Events

/-! # A non-gate allowance for every path of the generated prime-field program -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.NonGate

noncomputable section

open Execution EncodedBit ClassicalAlgorithms.Modular ClassicalRoutines.EllipticCurve
open PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Query.Sparse.Source Sampling.Recovery
open AlgorithmGate (NonGateBound)

private def modulusSpec (F : Field) : ModulusSpec F.w := ⟨F.p, F.prime.two_le, F.fits.le⟩

/-- The static allowance follows both scalar streams, including each terminal digit. -/
def schedule (F : Field) (s : Nat) : ResourcePool model :=
  ((Sampling.schedule (s + 4)).map (windowPool (modulusSpec F))).sum

lemma first_windows (F : Field) (s : Nat) :
    NonGateBound (scopedMeasuredWindows (pre F s) F.w s (FixedPrime.empty F s) F.params
      F.within F.odd F.nontrivial .empty (Reflection.Sparse.fastProgram F.params F.within))
      (schedule F s) :=
  scheduled _ (windowPool (modulusSpec F))
    (first_step (pre F s) F.w s (FixedPrime.empty F s) F.params F.within F.odd F.nontrivial
      (Reflection.Sparse.fastProgram F.params F.within) (modulusSpec F)) (Sampling.schedule (s + 4))

lemma later_windows (F : Field) (s : Nat) :
    NonGateBound (scopedLaterWindows (pre F s) F.w s (FixedPrime.empty F s) F.params
      F.within F.odd F.nontrivial .empty (Reflection.Sparse.fastProgram F.params F.within))
      (schedule F s) :=
  scheduled _ (windowPool (modulusSpec F))
    (later_step (pre F s) F.w s (FixedPrime.empty F s) F.params F.within F.odd F.nontrivial
      (Reflection.Sparse.fastProgram F.params F.within) (modulusSpec F)) (Sampling.schedule (s + 4))

private lemma branch {ctx post : RuntimeCtx .quantum} (flag : CInputRef ctx .bit)
    {yes no : Circuit model ctx post} {a b : ResourcePool model}
    (left : NonGateBound yes a) (right : NonGateBound no b) :
    NonGateBound (.ifBit flag yes no) (ResourcePool.max a b) := by
  intro event valid path
  rw [ResourcePool.count_max]
  change yes.Path ⊕ no.Path at path
  cases path with
  | inl small => exact (left event valid small).trans (Nat.le_max_left _ _)
  | inr large => exact (right event valid large).trans (Nat.le_max_right _ _)

variable (F : Field) (s : Nat)

/-- The scan is already charged on entry, so only the measured continuation remains. -/
def measured (later : Nat) : ResourcePool model :=
  let first := (prepareLoadPool F.w + schedule F s) + checkerPool F.w s
  let next := reloadPool F.w s (encoding F.w).width + (schedule F s + checkerPool F.w s)
  (first + ResourcePool.scale later next) + terminal F.w s

lemma measured_bound (later : Nat) :
    NonGateBound (measuredTail (pre F s) F.w s (FixedPrime.empty F s) F.params F.within
      F.odd F.nontrivial .empty (Reflection.Sparse.fastProgram F.params F.within)
      (source F s) later) (measured F s later) := by
  let base := pre F s
  let fresh := FixedPrime.empty F s
  let input := source F s
  have load := prepare_load_bound base F.w s (SmallOrder.Preparation.windowBaseCount s) fresh
  have rows := (cell_bound (ctx := chronologicalPreparedContext base F.w s fresh)
    2 (2 * (s + 4) + 1)).after_zero (first_windows F s)
  have verify := first_checker_bound (originalRetainedRead base F.w s fresh input)
    (roundResults base F.w s fresh)
  have pending := pending_bound base F.w s fresh input F.params F.within F.odd F.nontrivial
    (Reflection.Sparse.fastProgram F.params F.within) (later_windows F s)
  exact QuantumAlg.AlgorithmGate.NonGateBound.retry later ((load.seq rows).seq verify) pending
    (terminal_bound base F.w s fresh)

/-- Positive rounds pay one scan and the coordinatewise maximum of the two continuations. -/
def runBound : Nat → ResourcePool model
  | 0 => 0
  | later + 1 =>
    SmallOrder.Preparation.envelope model F.w s (SmallOrder.Preparation.windowBaseCount s) +
      ResourcePool.max (scanTailBudget .empty F.w s) (measured F s later)

lemma run_bound (rounds : Nat) :
    NonGateBound (run F s rounds).code (runBound F s rounds) := by
  cases rounds with
  | zero => exact NonGateBound.of_pool (fun _ => le_rfl)
  | succ later =>
    have tested := decision_bound (pre F s) .empty (SmallOrder.Preparation.windowBaseCount s)
      (source F s)
    have small := NonGateBound.of_pool
      (first := scanTail (pre F s) F.w s (FixedPrime.empty F s) .empty)
      (scan_tail_pool (pre F s) F.w s (FixedPrime.empty F s) .empty)
    exact tested.seq (branch (scanFlag (pre F s) F.w s) small (measured_bound F s later))

end

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.NonGate
