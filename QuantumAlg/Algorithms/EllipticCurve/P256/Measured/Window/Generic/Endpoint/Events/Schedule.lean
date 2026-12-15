/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Costs
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation.Corrections
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Events.Word
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Events.Table.Literal
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Resources.Schedule.NonGate

/-! # Every native label in the two 17-window streams -/

namespace QuantumAlg.EllipticCurve.P256.Measured.Window.EventLedger

open Execution ClassicalAlgorithms.Modular
open QuantumAlg.ClassicalRoutines QuantumAlg.ClassicalRoutines.EllipticCurve
open EncodedBit PrimeFieldShortWeierstrass
open Arithmetic.P256.Point.Window.Sampling
open Arithmetic.Point.Window.Query.Sparse.Sequence.BankScopeProgramData
open Arithmetic.Point.Window.Query.Sparse.Source.WindowProgramData
open Arithmetic.Point.Window.Sampling (schedule_query_sum)
open Arithmetic.Point.Window.Sampling.Recovery
open LogicalResources.FixedPrime.NonGate (windowPool windowCharge inverseMeasurements)
open ResourcePool (filter_literalScale)

noncomputable section

attribute [local instance] Classical.propDecidable

private lemma scale_mono {left right : ResourcePool ClosedModel} (amount : Nat)
    (bounded : left ≤ right) :
    ResourcePool.scale amount left ≤ ResourcePool.scale amount right := by
  rw [ResourcePool.le_iff_count] at bounded ⊢
  intro event
  rw [ResourcePool.count_scale, ResourcePool.count_scale]
  exact Nat.mul_le_mul_left amount (bounded event)

private lemma drop_reset (amount : Nat) :
    (ResourcePool.scale amount (oneScopedResetPool .empty)).filter liveEvent = 0 := by
  change (ResourcePool.scale amount (ResourcePool.singleton readoutLabel +
    ResourcePool.singleton (model := ClosedModel) (.gate .singleQubit))).filter liveEvent = _
  rw [filter_literalScale, Multiset.filter_add, dropMeasurement, dropGate, add_zero]
  exact nsmul_zero amount

private def literalMask : ResourcePool ClosedModel :=
  ResourcePool.singleton (label (.bit .xor)) +
    (ResourcePool.scale 256 (ResourcePool.singleton (label (.bit .copy))) +
      ResourcePool.singleton (label (.bit .xor)))

private def literalPoint (copies rows : Nat) : ResourcePool ClosedModel :=
  pointLabels copies rows + ResourcePool.scale 2 (literalMask + literalMask)

private lemma split_feedback (query packed extra : ResourcePool ClosedModel) (count : Nat) :
    query + ResourcePool.scale count (packed + extra) =
      (query + ResourcePool.scale count packed) + ResourcePool.scale count extra := by
  unfold ResourcePool.scale
  rw [smul_add, add_assoc]

private lemma mask_filter : literalMask.filter liveEvent = literalMask := by
  simp only [literalMask, filter_literalScale, Multiset.filter_add, keep_operation]

private lemma query_chain_split (low high : Nat) :
    queryChainPool 256 low high = queryAndPackingPool high low +
      ResourcePool.scale 2 (literalMask + literalMask) :=
  split_feedback
    (ResourcePool.scale 6
      (WindowLookup.RuntimeTable.FixedInsertion.Word.queryEventBudget (256 - 3) low high))
    (WindowLookup.measuredResetWordEnvelope .empty 256) (literalMask + literalMask) 2

private lemma filter_join {input query result extra : ResourcePool ClosedModel}
    (split : input = query + extra) (kept : query.filter liveEvent = result)
    (unchanged : extra.filter liveEvent = extra) :
    input.filter liveEvent = result + extra :=
  (congrArg (Multiset.filter liveEvent) split).trans
    ((Multiset.filter_add _ _ _).trans (congrArg₂ (· + ·) kept unchanged))

private lemma chain_filter (low high : Nat) :
    (queryChainPool 256 low high).filter liveEvent =
      literalPoint (2 * (2 ^ (high + low) * 256)) (2 ^ high * 2 ^ low) := by
  have masks : (ResourcePool.scale 2 (literalMask + literalMask)).filter liveEvent =
      ResourcePool.scale 2 (literalMask + literalMask) := by
    simp only [filter_literalScale, Multiset.filter_add, mask_filter]
  exact filter_join (query_chain_split low high) (query_labels high low) masks

private def filteredWindow (high low : Nat) : ResourcePool ClosedModel :=
  (WindowTables.TableFrame.envelope ClosedModel (high + low + 1)
    scopedMeasurementModulus).filter liveEvent +
      literalPoint (2 * (2 ^ (high + low) * 256)) (2 ^ high * 2 ^ low)

private lemma window_filter (index : ScopedWindowIndex) :
    (scopedWindowPool index).filter liveEvent =
      filteredWindow (index.queryHighRemaining 256) (index.queryLowWidth 256) := by
  have dropped : (inverseMeasurements (scopedActive index)).filter liveEvent = 0 :=
    drop_readoutScale _
  simp only [scopedWindowPool, windowPool, windowCharge, bankQueryPool]
  rw [Multiset.filter_add, drop_reset, zero_add, Multiset.filter_add, dropped, add_zero,
    Multiset.filter_add, chain_filter]
  rfl

private lemma filter_map {Index : Type} (values : Index → ResourcePool ClosedModel)
    (indices : List Index) :
    (indices.map values).sum.filter liveEvent =
      (indices.map (fun index => (values index).filter liveEvent)).sum :=
  (ResourcePool.filter_literalSum liveEvent (indices.map values)).trans
    (congrArg List.sum List.map_map)

private lemma schedule_filter :
    scopedSchedulePool.filter liveEvent =
      32 • filteredWindow 7 8 + 2 • filteredWindow 1 2 :=
  (filter_map scopedWindowPool (Arithmetic.Point.Window.Sampling.schedule 260)).trans <|
    (congrArg List.sum (List.map_congr_left (l := Arithmetic.Point.Window.Sampling.schedule 260)
      (fun i _ => window_filter i))).trans (schedule_query_sum 260 256 filteredWindow)

private def literalSchedule : ResourcePool ClosedModel :=
  ResourcePool.scale 32 (fullTableNativeLiteral + literalPoint 16777216 32768) +
    ResourcePool.scale 2 (tailTableNativeLiteral + literalPoint 4096 8)

private lemma table_bound (count : Nat) (point : ResourcePool ClosedModel)
    {actual literal : ResourcePool ClosedModel} (same : actual = literal) :
    ResourcePool.scale count (actual.filter liveEvent + point) ≤
      ResourcePool.scale count (literal + point) :=
  scale_mono count (ResourcePool.add_mono
    ((Multiset.filter_le liveEvent actual).trans_eq same) (le_refl _))

private lemma schedule_bound :
    scopedSchedulePool.filter liveEvent ≤ literalSchedule :=
  schedule_filter.trans_le (ResourcePool.add_mono
    (table_bound 32 (literalPoint 16777216 32768)
      ((originalFullTableEvents scopedMeasurementModulus).trans fullTableAllowance_eq_literal))
    (table_bound 2 (literalPoint 4096 8)
      ((originalTailTableEvents scopedMeasurementModulus).trans tailTableAllowance_eq_literal)))

end

end QuantumAlg.EllipticCurve.P256.Measured.Window.EventLedger
