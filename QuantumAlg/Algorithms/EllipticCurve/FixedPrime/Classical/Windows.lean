/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Boundary
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Charges
import all QuantumAlg.Core.Execution.Trace.Resident
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Metrics.Resources
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Resources
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Record.Lift
import all QuantumAlg.Core.Execution.Composition.Resources
import all QuantumAlg.Core.Base.Depth.WeightedCost
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Index
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Costs
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.QueryShape
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Sequence
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation.Corrections
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank.Space
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank.Classical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule

/-! # Space and classical work of both chronological schedules -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Classical

noncomputable section

open Execution EncodedBit ClassicalAlgorithms.Modular
open PrimeFieldShortWeierstrass.Arithmetic
open Point.Window
open Query.Sparse.Source Query.Sparse.Sequence
open Sampling Sampling.Recovery Boundary Circuit.PathMetric
open QuantumFourierTransform.Semiclassical.Window

attribute [local irreducible] Circuit.peakResidentSpace RuntimeCtx.residentSpace

def windowWork {total : Nat} (w : Nat) (index : WindowIndex total) : Nat :=
  BankScopeProgramData.bankWork w (index.queryHighRemaining w) (index.queryLowWidth w)

/-- The real tail uses its own low and high widths on each of the two schedules. -/
def scheduleWork (w s : Nat) :=
  queryTotal (s + 4) w (BankScopeProgramData.bankWork w)

def WindowBound {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (w cap : Nat) (code : Circuit (StoredWordInput.model services) ctx ctx) : Prop :=
  code.ClassicalBound (BankScopeProgramData.windowBits w + ctx.residentSpace .classicalBits) ∧
    WorkWithin code cap

private lemma window_reset_no_work {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (output : CWriteRef ctx (.finite 2))
    (services : ClassicalOracleModel) :
    WorkWithin (actualWindowResetCode ports output services) 0 := by
  intro path
  have bound := ResourcePool.weightedCount_mono Resource.Event.classicalOperationWeight
    (reset_window_pool_le ports output services path)
  simpa only [classicalWork, oneScopedResetPool, ResourcePool.scale, resetMeasurementEvent,
    ResourcePool.weightedCount_nsmul, ResourcePool.weightedCount_add,
    ResourcePool.weightedCount_singleton, Resource.Event.classicalOperationWeight,
    Nat.add_zero, Nat.mul_zero] using bound

private lemma window_inverse_no_work {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (services : ClassicalOracleModel) :
    WorkWithin (liftedInverse (operations := BitWord.model)
      (services := services) (allowAllocation := true) ports) 0 := by
  intro path
  let inverse := inverseCode (operations := BitWord.model) (services := services) ports
  have actual := Circuit.resourcePool_embed (allowAllocation := true)
    (ContextEmbedding.identity ctx) inverse path
  have bound := ResourcePool.weightedCount_mono Resource.Event.classicalOperationWeight
    (inverseCode_pool_le (operations := BitWord.model) (services := services) ports path)
  apply (congrArg (ResourcePool.weightedCount Resource.Event.classicalOperationWeight)
    actual).trans_le
  simpa only [ResourcePool.weightedCount_nsmul, ResourcePool.weightedCount_add,
    ResourcePool.weightedCount_singleton, Resource.Event.classicalOperationWeight,
    Nat.add_zero, Nat.mul_zero] using bound

attribute [local irreducible] Circuit.resourcePool BankScopeProgramData.bankWithScopedQueries
  BankScopeProgramData.bankWork BankScopeProgramData.windowBits
  actualWindowResetCode liftedInverse

private lemma measured {ctx : RuntimeCtx .quantum} {total active w cap : Nat}
    (ports : Ports ctx total active) (output : CWriteRef ctx (.finite 2))
    {services : ClassicalOracleModel}
    (bank : Circuit (StoredWordInput.model services) ctx ctx)
    (bound : WindowBound w cap bank) :
    WindowBound w cap ((actualWindowResetCode ports output services).seq (bank.seq
      (liftedInverse (operations := BitWord.model) (services := services)
        (allowAllocation := true) ports))) := by
  have unchanged := Nat.le_add_left (ctx.residentSpace .classicalBits)
    (BankScopeProgramData.windowBits w)
  constructor
  · refine Circuit.ClassicalBound.seq ?_ (bound.1.seq ?_)
    · unfold actualWindowResetCode
      exact Circuit.ClassicalBound.placed _ unchanged
    · unfold liftedInverse
      exact Circuit.ClassicalBound.placed _ unchanged
  · have bound := work_seq _ _ (window_reset_no_work ports output services)
      (work_seq bank _ bound.2 (window_inverse_no_work ports services))
    rwa [Nat.add_zero, Nat.zero_add] at bound

private lemma scheduled {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    {w total : Nat} (code : WindowIndex total → Circuit (StoredWordInput.model services) ctx ctx)
    (each : ∀ index, WindowBound w (windowWork w index) (code index))
    (indices : List (WindowIndex total)) :
    WindowBound w ((indices.map (windowWork w)).sum) (sequenceCode code indices) := by
  induction indices with
  | nil =>
    rw [List.map_nil, List.sum_nil]
    refine ⟨Circuit.ClassicalBound.identity (Nat.le_add_left _ _), ?_⟩
    intro path
    exact (classicalWork.empty _).le
  | cons head rest ih =>
    rw [List.map_cons, List.sum_cons]
    exact ⟨(each head).1.seq ih.1, work_seq _ _ (each head).2 ih.2⟩

private lemma all_windows {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    {s w : Nat} (code : WindowIndex (s + 4) → Circuit (StoredWordInput.model services) ctx ctx)
    (each : ∀ index, WindowBound w (windowWork w index) (code index)) :
    WindowBound w (scheduleWork w s) (sequenceCode code (schedule (s + 4))) := by
  have total : ((schedule (s + 4)).map (windowWork w)).sum = scheduleWork w s :=
    schedule_query_sum (s + 4) w (BankScopeProgramData.bankWork w)
  rw [← total]
  exact scheduled code each (schedule (s + 4))

attribute [local irreducible] Circuit.Path

variable (base : RuntimeCtx .quantum) (w s : Nat) (empty : base.quantumWires = [])
  (params : Sparse.Parameters) (within : Sparse.width params ≤ w)
  (odd : Sparse.modulus params % 2 = 1) (nontrivial : 1 < Sparse.modulus params)
  (services : ClassicalOracleModel) (reflection : WindowReflection w)
  (spec : ModulusSpec w) (positive : 0 < w)

private abbrev first_reset : CWriteRef (FirstBank base w s empty) (.finite 2) :=
  MeasurementCells.reference (chronologicalPreparedContext base w s empty) 2
    (retryPositionsCount s) 0

include spec

private lemma bank_bound {rows high low : Nat} {ctx : RuntimeCtx .quantum}
    (data : BankScopeProgramData params w rows high low ctx)
    (address : Nat.le (Nat.add high low) 15) (fits : Nat.le (Nat.pow 2 low) w) :
    WindowBound (services := services) w (BankScopeProgramData.bankWork w high low)
      (data.bankWithScopedQueries services reflection) :=
  And.intro
    (fun path => BankScopeProgramData.bankWithScopedQueries_bits data services reflection spec
      address fits path)
    (fun path => BankScopeProgramData.bankWithScopedQueries_classical_le data services
      reflection spec path)

include positive

private lemma first_step (i : WindowIndex (s + 4)) :
    WindowBound w (windowWork w i)
      (scopedFirstStep base w s empty params within odd nontrivial services reflection i) := by
  let data := chronologicalBankProgramData base w s empty params within odd nontrivial i
  let ports := retainedWindowPorts data (s + 4) i.start (chronological_window_within i w)
  exact measured (services := services) ports (first_reset base w s empty) _
    (bank_bound w params services reflection spec (retainWindowBankData data (s + 4))
      (i.queryAddressBound w) (i.queryUnary_fits w positive))

private lemma later_step (i : WindowIndex (s + 4)) :
    WindowBound w (windowWork w i)
      (scopedPaidStep base w s empty params within odd nontrivial services reflection i) := by
  let data := retryWindowData base w s empty params within odd nontrivial i
  let ports := retryWindowPorts base w s empty params within odd nontrivial i
  exact measured (services := services) ports (retryResetResult base w s empty) _
    (bank_bound w params services reflection spec data
      (i.queryAddressBound w) (i.queryUnary_fits w positive))

lemma first_windows :
    WindowBound w (scheduleWork w s)
      (scopedMeasuredWindows base w s empty params within odd nontrivial services reflection) :=
  all_windows _ (first_step base w s empty params within odd nontrivial services reflection
    spec positive)

lemma later_windows :
    WindowBound w (scheduleWork w s)
      (scopedLaterWindows base w s empty params within odd nontrivial services reflection) :=
  all_windows _ (later_step base w s empty params within odd nontrivial services reflection
    spec positive)

end

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Classical
