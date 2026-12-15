/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Scoped.Tally
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped.WindowCharge
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation.ResetMeasurementCount
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Metrics.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank.QueryFloor
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.QueryShape
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Costs
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Resources.Sequence
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Sequence

/-! # One schedule calculation for the opening and every paid retry -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Scoped

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open PrimeFieldShortWeierstrass.Arithmetic
open Point.Window
open Query.Sparse.Source Sampling Sampling.Recovery
open Query.Sparse.Sequence.BankScopeProgramData ClassicalAlgorithms.Modular Circuit.PathMetric

/-- A complete two-stream schedule uses each actual address split, including the tail. -/
def scheduleReads (w s : Nat) : Nat :=
  queryTotal (s + 4) w (fun high low => 8 * w + 2 * (high + low + 1))

def queryFloor (w s : Nat) : Nat :=
  queryTotal (s + 4) w (bankFloor w)

private lemma sequence_floor {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    {n : Nat} (window : WindowIndex n → Circuit (StoredWordInput.model services) ctx ctx)
    (floor : WindowIndex n → Nat)
    (paid : ∀ index path, floor index ≤ classicalWork.charge (window index) path)
    (indices : List (WindowIndex n)) :
    ∀ path, (indices.map floor).sum ≤ classicalWork.charge (sequenceCode window indices) path := by
  induction indices with
  | nil => exact fun _ => Nat.zero_le _
  | cons head rest ih =>
    intro path
    rw [List.map_cons, List.sum_cons]
    exact (Nat.add_le_add (paid head path.1) (ih path.2)).trans_eq
      (classicalWork.serial (window head) (sequenceCode window rest) path).symm

private lemma cut_tally {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (w high low : Nat) (step : Circuit (StoredWordInput.model services) ctx ctx)
    (charged : ScopedCutCharge w high low step) :
    Tally (8 * w + 2 * (high + low + 1)) (bankFloor w high low) step :=
  ⟨charged.1, charged.2⟩

private def readsAt {n : Nat} (w : Nat) (i : WindowIndex n) : Nat :=
  8 * w + 2 * (i.queryHighRemaining w + i.queryLowWidth w + 1)

private def floorAt {n : Nat} (w : Nat) (i : WindowIndex n) : Nat :=
  bankFloor w (i.queryHighRemaining w) (i.queryLowWidth w)

private lemma read_sum (w s : Nat) :
    ((schedule (s + 4)).map (readsAt w)).sum = scheduleReads w s :=
  schedule_query_sum (s + 4) w (fun high low => 8 * w + 2 * (high + low + 1))

private lemma floor_sum (w s : Nat) :
    ((schedule (s + 4)).map (floorAt w)).sum = queryFloor w s :=
  schedule_query_sum (s + 4) w (bankFloor w)

private lemma sequence_tally {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    {n : Nat} (window : WindowIndex n → Circuit (StoredWordInput.model services) ctx ctx)
    (amount minimum : WindowIndex n → Nat)
    (paid : ∀ i, Tally (amount i) (minimum i) (window i))
    (indices : List (WindowIndex n)) :
    Tally (indices.map amount).sum (indices.map minimum).sum (sequenceCode window indices) :=
  ⟨sequenceCode_event_count window (resetMeasurementEvent services) amount indices
      (fun i => (paid i).1),
    sequence_floor window minimum (fun i => (paid i).2) indices⟩

attribute [local irreducible] bankFloor Tally ScopedCutCharge
  WindowIndex.queryHighRemaining WindowIndex.queryLowWidth

private lemma cut_sequence {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    {n : Nat} (w : Nat) (window : WindowIndex n → Circuit (StoredWordInput.model services) ctx ctx)
    (each : ∀ i : WindowIndex n,
      ScopedCutCharge w (i.queryHighRemaining w) (i.queryLowWidth w) (window i))
    (indices : List (WindowIndex n)) :
    Tally (indices.map (readsAt w)).sum (indices.map (floorAt w)).sum
      (sequenceCode window indices) :=
  sequence_tally window (readsAt w) (floorAt w)
    (fun i => cut_tally w (i.queryHighRemaining w) (i.queryLowWidth w) (window i) (each i))
    indices

attribute [local irreducible] scheduleReads queryFloor readsAt floorAt schedule

private lemma schedule_charge {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (w s : Nat) (window : WindowIndex (s + 4) → Circuit (StoredWordInput.model services) ctx ctx)
    (each : ∀ i : WindowIndex (s + 4),
      ScopedCutCharge w (i.queryHighRemaining w) (i.queryLowWidth w) (window i)) :
    Tally (scheduleReads w s) (queryFloor w s) (sequenceCode window (schedule (s + 4))) := by
  rw [← read_sum w s, ← floor_sum w s]
  exact cut_sequence w window each (schedule (s + 4))

variable (base : RuntimeCtx .quantum) (w s : Nat) (empty : base.quantumWires = [])
  (params : Sparse.Parameters) (within : Sparse.width params ≤ w)
  (odd : Sparse.modulus params % 2 = 1) (nontrivial : 1 < Sparse.modulus params)
  (services : ClassicalOracleModel) (reflection : WindowReflection w)
  (spec : ModulusSpec w)

include spec in
lemma first_schedule :
    Tally (scheduleReads w s) (queryFloor w s)
      (scopedMeasuredWindows base w s empty params within odd nontrivial services reflection) :=
  schedule_charge w s
    (scopedFirstStep base w s empty params within odd nontrivial services reflection)
    (first_cut_charge base w s empty params within odd nontrivial services reflection spec)

include spec in
lemma later_schedule :
    Tally (scheduleReads w s) (queryFloor w s)
      (scopedLaterWindows base w s empty params within odd nontrivial services reflection) :=
  schedule_charge w s
    (scopedPaidStep base w s empty params within odd nontrivial services reflection)
    (later_cut_charge base w s empty params within odd nontrivial services reflection spec)

end

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Scoped
