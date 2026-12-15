/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Events.Setup
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Events.Schedule
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Resources.Retry.Inventory

/-! # The first attempt, both retries and terminal result packing -/

namespace QuantumAlg.EllipticCurve.P256.Measured.Window.EventLedger

open Execution ClassicalAlgorithms.Modular
open LogicalResources.FixedPrime
open QuantumAlg.ClassicalRoutines QuantumAlg.ClassicalRoutines.EllipticCurve
open EncodedBit PrimeFieldShortWeierstrass
open Arithmetic.P256.Point.Window.Sampling
open Arithmetic.Point.Window.Query.Sparse.Sequence.BankScopeProgramData
open Arithmetic.Point.Window.Query.Sparse.Source.WindowProgramData
open Arithmetic.Point.Window.Sampling.Recovery
open ResourcePool (filter_literalScale)
open Arithmetic.Point.Window.Factory Arithmetic.Point.Window.Query.Sparse.Source

noncomputable section

attribute [local instance] Classical.propDecidable

private def literalLoad : ResourcePool ClosedModel :=
  ResourcePool.scale 512 (ResourcePool.singleton (label (.bit .copy)))

private def literalVerification : ResourcePool ClosedModel :=
  literalNearestExposure + (literalScalar 260 + (literalEquality +
    (ResourcePool.singleton (label (.bit .and)) + ResourcePool.singleton (label (.bit .and)))))

private def literalOutput : ResourcePool ClosedModel :=
  ResourcePool.ofList [label (.nominalEncoding (.packOption 260))]

private def literalOpening : ResourcePool ClosedModel :=
  (literalPreparation + literalLoad + literalSchedule) + literalVerification

private def literalRetry : ResourcePool ClosedModel :=
  (literalOffset + literalLoad) + (literalSchedule + literalVerification)

private def literalRemainder : ResourcePool ClosedModel :=
  (literalOpening + ResourcePool.scale 2 literalRetry) + literalOutput

private lemma verification_eq : checkerPool 256 256 = literalVerification :=
  let check := ResourcePool.singleton (label (.bit .and))
  congrArg₂ (· + ·) nearest_exposure_eq_literal
    (congrArg₂ (· + ·) (scalar_eq_literal 260)
      (congrArg (fun pool => pool + (check + check)) point_comparison_eq_literal))

private lemma load_filter :
    (loaderEventPool .empty 512 512).filter liveEvent = literalLoad := by
  change (ResourcePool.scale 512 (ResourcePool.singleton (label (.bit .copy))) +
    512 • ResourcePool.singleton (model := ClosedModel) (.gate .singleQubit)).filter liveEvent = _
  rw [Multiset.filter_add, drop_gateScale, add_zero, filter_literalScale, keep_operation]
  rfl

private lemma prepare_filter :
    (prepareLoadPool 256).filter liveEvent = literalLoad := by
  unfold prepareLoadPool
  rw [Multiset.filter_add, show 256 + 256 = 512 by rfl, load_filter]
  unfold ResourcePool.scale
  rw [drop_scale zeroLabel (fun retained => retained.2.2 rfl), zero_add]

attribute [local irreducible] literalPreparation literalVerification literalLoad literalOffset
  literalSchedule scopedSchedulePool

private lemma opening_remainder :
    openingPool.filter liveEvent ≤ literalOpening := by
  unfold openingPool literalOpening
  rw [Multiset.filter_add, Multiset.filter_add, Multiset.filter_add, prepare_filter,
    show SmallOrder.Preparation.windowBaseCount 256 = 16 by rfl, preparation_eq,
    verification_eq]
  exact ResourcePool.add_mono (ResourcePool.add_mono
    (ResourcePool.add_mono (Multiset.filter_le _ _) (le_refl _)) schedule_bound)
    (Multiset.filter_le _ _)

private lemma retry_remainder :
    paidPool.filter liveEvent ≤ literalRetry := by
  unfold paidPool NonGate.reloadPool literalRetry
  rw [Multiset.filter_add, Multiset.filter_add, Multiset.filter_add, drop_reset, zero_add,
    show 256 + 256 = 512 by rfl, load_filter, offset_eq_literal, Multiset.filter_add,
    verification_eq]
  exact ResourcePool.add_mono (ResourcePool.add_mono (Multiset.filter_le _ _) (le_refl _))
    (ResourcePool.add_mono schedule_bound (Multiset.filter_le _ _))

private lemma terminal_remainder :
    terminalPool.filter liveEvent ≤ literalOutput := by
  unfold terminalPool NonGate.terminal
  rw [Multiset.filter_add, drop_reset, zero_add]
  exact Multiset.filter_le _ _

attribute [local irreducible] openingPool paidPool terminalPool literalOpening literalRetry
  literalOutput

private lemma filtered_add_bound {a b x y : ResourcePool ClosedModel}
    (left : a.filter liveEvent ≤ x) (right : b.filter liveEvent ≤ y) :
    (a + b).filter liveEvent ≤ x + y :=
  (Multiset.filter_add _ _ _).trans_le (ResourcePool.add_mono left right)

private lemma filtered_retry_bound :
    (ResourcePool.scale 2 paidPool).filter liveEvent ≤ ResourcePool.scale 2 literalRetry :=
  (filter_literalScale _ _ _).trans_le (scale_mono 2 retry_remainder)

private lemma three_round_remainder :
    threeRoundPool.filter liveEvent ≤ literalRemainder :=
  filtered_add_bound (filtered_add_bound opening_remainder filtered_retry_bound)
    terminal_remainder

end

end QuantumAlg.EllipticCurve.P256.Measured.Window.EventLedger
