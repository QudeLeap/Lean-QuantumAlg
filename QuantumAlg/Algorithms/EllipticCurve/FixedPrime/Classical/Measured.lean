/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Boundary
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Frames
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Charges
import all QuantumAlg.Core.Execution.Trace.Resident
import all QuantumAlg.Core.Execution.Trace.Resident.Control
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Metrics.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Empty
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Probability
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Program

/-! # All-path bounds after the order decision, for any number of retries -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Classical

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open PrimeFieldShortWeierstrass.Arithmetic
open Point.Window
open Query.Sparse.Source Sampling Sampling.Recovery Boundary Circuit.PathMetric

attribute [local irreducible] Circuit.peakResidentSpace RuntimeCtx.residentSpace

/-- After the first verification, all attempts reuse the retained result and verifier cells. -/
def liveScratch (w s bank : Nat) :=
  max (max (drawBits w s) (w + w)) (max bank (max (checkerBits w s) (resultBits s)))

def measuredBits (w s bank : Nat) := liveScratch w s bank + liveBits w s

def firstWork (w windows check : Nat) := (w + w + (0 + windows)) + check

def paidWork (w s windows check : Nat) :=
  drawCost w s + (0 + (w + w)) + (windows + check)

def measuredWork (w s windows check later : Nat) :=
  firstWork w windows check + later * paidWork w s windows check + 1

private lemma bounded_frame {a b c x y z : Nat}
    (cap : a ≤ x) (frame : b = c + z) (fits : c ≤ y) : a + b ≤ x + y + z :=
  (Nat.add_le_add cap (frame.trans_le (Nat.add_le_add fits (Nat.le_refl z)))).trans_eq
    (Nat.add_assoc x y z).symm

variable (base : RuntimeCtx .quantum) (w s : Nat) (empty : base.quantumWires = [])
  (params : Sparse.Parameters) (within : Sparse.width params ≤ w)
  (odd : Sparse.modulus params % 2 = 1) (nontrivial : 1 < Sparse.modulus params)
  (services : ClassicalOracleModel) (reflection : WindowReflection w)
  (input : CInputRef base (Input.shape w s))

private abbrev loaded :=
  Factory.Prepared.prepareAndLoad base w s (SmallOrder.Preparation.windowBaseCount s)
    empty services

private abbrev opening :=
  scopedMeasuredContinuation base w s empty params within odd nontrivial services reflection

private abbrev checked :=
  scopedFirstVerifier base w s empty services input

private abbrev repeated :=
  scopedLaterRound base w s empty params within odd nontrivial services reflection input

private abbrev paid :=
  scopedPaidRetry base w s empty params within odd nontrivial services reflection input

private abbrev terminal :=
  actualRetryTail base w s empty (services := services)

private lemma loaded_peak :
    (loaded base w s empty services).ClassicalBound
      (w + w + (chronologicalPreparedContext base w s empty).residentSpace .classicalBits) := by
  unfold loaded Factory.Prepared.prepareAndLoad
  exact initial_load_peak _ _ _ _ _ _ _

private lemma reload_peak :
    (retryLoad base w s empty services input).ClassicalBound
      (max (drawBits w s) (w + w) +
        (RetryContext base w s empty).residentSpace .classicalBits) := by
  let bank := retryOwnedBank base w s empty
  let physical := Factory.Prepared.layout w
  let bankEq := (retryOwnedBank_layout base w s empty).symm
  exact restart_peak bank physical (retryPhysicalWires base w s empty)
    (@retry_load_positions _ w bank physical bankEq)
    (@retry_load_placement _ w bank physical bankEq)
    (retryBorrowedInput base w s empty input) (retryRawWrite base w s empty)
    (retryResetResult base w s empty) services

private lemma retry_checker_peak :
    (retryVerify base w s empty services input).ClassicalBound
      (checkerBits w s + (RetryContext base w s empty).residentSpace .classicalBits) := by
  unfold retryVerify
  exact checker_peak (services := services) _ _ _ _ _ _ _

private lemma terminal_peak :
    (terminal base w s empty services).ClassicalBound
      (resultBits s + (RetryContext base w s empty).residentSpace .classicalBits) := by
  unfold terminal actualRetryTail fullBankReset
  exact Circuit.ClassicalBound.seq (.placed _ (Nat.le_add_left _ _)) (pack_peak _ _)

private lemma terminal_work :
    WorkWithin (terminal base w s empty services) 1 :=
  work_seq _ _ (full_reset_work (Factory.Prepared.layout w) (retryPhysicalWires base w s empty)
    (retryResetResult base w s empty) services)
    (terminal_pack_work services (retryVerification base w s empty))

variable {bank windows check : Nat}

section Resident

attribute [local irreducible] Circuit.ClassicalBound

attribute [local irreducible] drawBits checkerBits resultBits verifierBits preparedBits

private def limit (base : RuntimeCtx .quantum) (w s bank : Nat) :=
  measuredBits w s bank + base.residentSpace .classicalBits

private lemma live_fit :
    (RetryContext base w s empty).residentSpace .classicalBits ≤ limit base w s bank :=
  (live_bits base w s empty).trans_le (Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_refl _))

private lemma frame_fit {work actual storage : Nat}
    (cap : work ≤ liveScratch w s bank)
    (frame : actual = storage + base.residentSpace .classicalBits)
    (fits : storage ≤ liveBits w s) :
    work + actual ≤ limit base w s bank :=
  bounded_frame cap frame fits

private lemma retained_fit :
    retainedBits w s ≤ liveBits w s := Nat.le_add_left _ _

private lemma load_fit :
    w + w + (chronologicalPreparedContext base w s empty).residentSpace .classicalBits ≤
      limit base w s bank :=
  frame_fit base w s (bank := bank) ((Nat.le_max_right _ _).trans (Nat.le_max_left _ _))
    (prepared_bits base w s empty) ((Nat.le_add_left _ _).trans (retained_fit w s))

private lemma first_windows_fit :
    bank + (FirstBank base w s empty).residentSpace .classicalBits ≤ limit base w s bank :=
  frame_fit base w s (bank := bank) ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
    (retained_bits base w s empty) (retained_fit w s)

private lemma verify_fit :
    checkerBits w s + (RetryContext base w s empty).residentSpace .classicalBits ≤
      limit base w s bank :=
  frame_fit base w s (bank := bank)
    (((Nat.le_max_left _ _).trans (Nat.le_max_right _ _)).trans (Nat.le_max_right _ _))
    (live_bits base w s empty) (Nat.le_refl _)

variable
  (firstBound : (scopedMeasuredWindows base w s empty params within odd nontrivial
    services reflection).ClassicalBound
      (bank + (FirstBank base w s empty).residentSpace .classicalBits))
  (laterBound : (scopedLaterWindows base w s empty params within odd nontrivial
    services reflection).ClassicalBound
      (bank + (RetryContext base w s empty).residentSpace .classicalBits))

private lemma verify_peak :
    (checked base w s empty services input).ClassicalBound
      (checkerBits w s + (RetryContext base w s empty).residentSpace .classicalBits) :=
  first_checker_peak (services := services) (originalRetainedRead base w s empty input)
    (roundResults base w s empty)

include firstBound in
private lemma continuation_peak :
    (opening base w s empty params within odd nontrivial services reflection).ClassicalBound
      (limit base w s bank) := by
  have reserve : (reserveWindowResults base w s empty services).ClassicalBound
      ((FirstBank base w s empty).residentSpace .classicalBits) :=
    Circuit.ClassicalBound.reserve (model := StoredWordInput.model services)
      (chronologicalPreparedContext base w s empty) 2 (2 * (s + 4) + 1)
  have windows := first_windows_fit (bank := bank) base w s empty
  have allocated := (Nat.le_add_left ((FirstBank base w s empty).residentSpace .classicalBits)
    bank).trans windows
  exact (reserve.mono allocated).seq (firstBound.mono windows)

include firstBound in
private lemma opening_peak :
    let load := loaded base w s empty services
    let run := opening base w s empty params within odd nontrivial services reflection
    let verify := checked base w s empty services input
    ((load.seq run).seq verify).ClassicalBound (limit base w s bank) := by
  have load := (loaded_peak base w s empty services).mono (load_fit (bank := bank) base w s empty)
  have windows := continuation_peak base w s empty params within odd nontrivial services
    reflection firstBound
  have verify := verify_peak base w s empty services input
  exact (load.seq windows).seq (verify.mono (verify_fit (bank := bank) base w s empty))

include laterBound in
private lemma paid_peak :
    (paid base w s empty params within odd nontrivial services reflection input).ClassicalBound
      (limit base w s bank) := by
  have load := reload_peak base w s empty services input
  have verify := retry_checker_peak base w s empty services input
  have live := live_bits base w s empty
  have loadFits := frame_fit base w s (bank := bank)
    (work := max (drawBits w s) (w + w)) (Nat.le_max_left _ _) live (Nat.le_refl _)
  have windows := frame_fit base w s (bank := bank) (work := bank)
    ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _)) live (Nat.le_refl _)
  exact (load.mono loadFits).seq
    ((laterBound.mono windows).seq (verify.mono (verify_fit (bank := bank) base w s empty)))

include firstBound laterBound in
lemma measured_peak (later : Nat) :
    (measuredTail base w s empty params within odd nontrivial services reflection input
      later).ClassicalBound (measuredBits w s bank + base.residentSpace .classicalBits) := by
  have start := opening_peak base w s empty params within odd nontrivial services reflection
    input firstBound
  have ready := live_fit (bank := bank) base w s empty
  have charged := paid_peak base w s empty params within odd nontrivial services reflection
    input laterBound
  have every := Circuit.ClassicalBound.branches (model := StoredWordInput.model services)
    (retryAccepted base w s empty) (Circuit.ClassicalBound.identity ready) charged
  refine (start.seq (Circuit.ClassicalBound.range later (fun _ => repeated base w s empty
    params within odd nontrivial services reflection input) ready (fun _ => every))).seq
      ((terminal_peak base w s empty services).mono ?_)
  exact frame_fit base w s (bank := bank)
    (((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)).trans (Nat.le_max_right _ _))
    (live_bits base w s empty) (Nat.le_refl _)

end Resident

section Work

variable (card : (checkingPool services w s).card ≤ check)
  (firstBound : WorkWithin (scopedMeasuredWindows base w s empty params within odd nontrivial
    services reflection) windows)
  (laterBound : WorkWithin (scopedLaterWindows base w s empty params within odd nontrivial
    services reflection) windows)

include card firstBound in
lemma opening_work :
    let load := loaded base w s empty services
    let run := opening base w s empty params within odd nontrivial services reflection
    let verify := checked base w s empty services input
    WorkWithin ((load.seq run).seq verify) (firstWork w windows check) := by
  have init := prepare_and_load_work base w s (SmallOrder.Preparation.windowBaseCount s)
    empty services
  have reserve := result_cell_work (ctx := chronologicalPreparedContext base w s empty)
    services 2 (2 * (s + 4) + 1)
  exact work_seq _ _ (work_seq _ _ init (work_seq _ _ reserve firstBound))
    (initial_checker_work base empty services input card)

include card laterBound in
lemma paid_work :
    WorkWithin (paid base w s empty params within odd nontrivial services reflection input)
      (paidWork w s windows check) :=
  work_seq _ _ (retry_load_work base empty services input)
    (work_seq _ _ laterBound (retry_checker_work base empty services input card))

include card laterBound in
lemma pending_work :
    WorkWithin (repeated base w s empty params within odd nontrivial services reflection input)
      (paidWork w s windows check) := by
  intro path
  change Unit ⊕ (paid base w s empty params within odd nontrivial services reflection input).Path
    at path
  cases path with
  | inl skipped => exact Nat.zero_le _
  | inr selected =>
    exact paid_work base w s empty params within odd nontrivial services reflection input
      card laterBound selected

include card firstBound laterBound in
lemma measured_work (later : Nat) :
    WorkWithin (measuredTail base w s empty params within odd nontrivial services reflection input
      later) (measuredWork w s windows check later) := by
  have start := opening_work base w s empty params within odd nontrivial services reflection
    input card firstBound
  have next := pending_work base w s empty params within odd nontrivial services reflection
    input card laterBound
  exact work_seq _ _ (work_seq _ _ start (classicalWork.forRange_le _ _ next later))
    (terminal_work base w s empty services)

end Work

end

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Classical
