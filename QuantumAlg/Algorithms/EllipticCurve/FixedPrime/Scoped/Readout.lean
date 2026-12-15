/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Scoped.Tally
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Scoped.Schedule
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Boundary
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Initialization
import all QuantumAlg.Core.Base.Accounting.ResourcePool
import all QuantumAlg.Core.Execution.Measurement.Cells
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Nearest.StoredOrder.Coordinates
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame.Coordinates
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Restoration
import all QuantumAlg.Core.Execution.Restart.ResourceCount
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Probability
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation.ResetMeasurementCount

/-! # Exact measurements and work floors on every positive scoped retry path -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Scoped

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open PrimeFieldShortWeierstrass.Arithmetic
open Point.Window
open Query.Sparse.Source Sampling Sampling.Recovery
open ClassicalAlgorithms.Modular

private lemma allocate_measurements {ctx : RuntimeCtx .quantum}
    (services : ClassicalOracleModel) (dimension : ℕ+) (count : Nat)
    (path : (MeasurementCells.allocate (model := StoredWordInput.model services)
      ctx dimension count).Path) :
    resetMeasurements (MeasurementCells.allocate (model := StoredWordInput.model services)
      ctx dimension count) path = 0 := by
  change ResourcePool.count (resetMeasurementEvent services) (ResourcePool.ofList
    ((MeasurementCells.allocate (model := StoredWordInput.model services)
      ctx dimension count).eventTrace path)) = 0
  rw [MeasurementCells.allocate_eventTrace, ResourcePool.ofList_nil, ResourcePool.count_zero]

variable (base : RuntimeCtx .quantum) (w s : Nat) (empty : base.quantumWires = [])
  (params : Sparse.Parameters) (within : Sparse.width params ≤ w)
  (odd : Sparse.modulus params % 2 = 1) (nontrivial : 1 < Sparse.modulus params)
  (services : ClassicalOracleModel) (reflection : WindowReflection w)
  (input : CInputRef base (Input.shape w s))

private lemma first_verifier
    (path : (scopedFirstVerifier base w s empty services input).Path) :
    resetMeasurements (scopedFirstVerifier base w s empty services input) path = 0 :=
  retained_verifier_count_zero services
    (originalRetainedRead base w s empty input) (roundResults base w s empty)
    (resetMeasurementEvent services) (fun _ impossible => nomatch impossible) path

private lemma later_verifier (path : (retryVerify base w s empty services input).Path) :
    resetMeasurements (retryVerify base w s empty services input) path = 0 := by
  unfold retryVerify
  exact CandidateCheck.Native.Nearest.stored_checker_count_zero
    (resetMeasurementEvent services) (fun _ impossible => nomatch impossible) _ _ _ _ _ _ _ path

private lemma terminal_charge :
    let code := actualRetryTail base w s empty (services := services)
    ∀ path : code.Path, resetMeasurements code path = (encoding w).width :=
  fun path => (Cost.retry_terminal_measurements base w s empty services path).trans
    (Boundary.retry_systemCount base w s empty)

variable (spec : ModulusSpec w)

include spec in
private lemma opening_charge :
    Tally (scheduleReads w s) (queryFloor w s)
      (scopedFirstVerified base w s empty params within odd nontrivial services reflection
        input) := by
  let rows := SmallOrder.Preparation.windowBaseCount s
  let prepare := Factory.Prepared.code base w s rows empty services input
  let allocate := reserveWindowResults base w s empty services
  let windows := scopedMeasuredWindows base w s empty params within odd nontrivial services
    reflection
  let verify := scopedFirstVerifier base w s empty services input
  have paid := first_schedule base w s empty params within odd nontrivial services reflection spec
  have retained := prefix_charge (services := services) allocate windows (extra := 0)
    (allocate_measurements (ctx := chronologicalPreparedContext base w s empty) services 2
      (2 * (s + 4) + 1)) paid
  have opened := prefix_charge (services := services) prepare (allocate.seq windows)
    (extra := 0)
    (Cost.actual_prepared_measurements base w s rows empty services input) retained
  exact verify_charge (prepare.seq (allocate.seq windows)) verify opened
    (first_verifier base w s empty services input)

include spec in
private lemma paid_charge :
    Tally (scheduleReads w s + (encoding w).width) (queryFloor w s)
      (scopedPaidRetry base w s empty params within odd nontrivial services reflection input) := by
  let reload := retryLoad base w s empty services input
  let windows := scopedLaterWindows base w s empty params within odd nontrivial services reflection
  let verify := retryVerify base w s empty services input
  have paid := later_schedule base w s empty params within odd nontrivial services reflection spec
  have checked := verify_charge windows verify paid (later_verifier base w s empty services input)
  have count := Cost.retry_load_measurements base w s empty services input
  exact prefix_charge reload (windows.seq verify) (extra := (encoding w).width)
    (fun path => (count path).trans (Boundary.retry_systemCount base w s empty)) checked

private lemma positive_readouts (w s : Nat) :
    0 < scheduleReads w s + (encoding w).width := by
  rw [encoding_width]
  omega

include spec in
/-- The physical scoped driver charges the terminal reset exactly once, and reloads only
when a later slot actually runs. No supported-path or large-order premise is needed. -/
lemma measured_attempts (later : Nat) :
    AttemptCost later (scheduleReads w s + (encoding w).width) (queryFloor w s)
      (scopedRetryRun base w s empty params within odd nontrivial services reflection
        input (later + 1)).code :=
  attempts_charge (retryAccepted base w s empty)
    (scopedFirstVerified base w s empty params within odd nontrivial services reflection input)
    (scopedPaidRetry base w s empty params within odd nontrivial services reflection input)
    (actualRetryTail base w s empty (services := services)) later (positive_readouts w s)
    (opening_charge base w s empty params within odd nontrivial services reflection input spec)
    (paid_charge base w s empty params within odd nontrivial services reflection input spec)
    (terminal_charge base w s empty services)

end

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Scoped
