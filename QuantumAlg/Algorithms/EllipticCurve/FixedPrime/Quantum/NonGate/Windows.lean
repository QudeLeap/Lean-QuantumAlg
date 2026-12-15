/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Boundary
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Resources
import all QuantumAlg.Core.Execution.Composition.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank.NonGate
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.QueryShape
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Sequence
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Resources

/-! # Table, query, feedback and readout events on both chronological schedules -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.NonGate

noncomputable section

open Execution EncodedBit ClassicalAlgorithms.Modular
open PrimeFieldShortWeierstrass.Arithmetic
open Point.Window
open Query.Sparse.Source Query.Sparse.Sequence
open Sampling Sampling.Recovery Boundary QuantumFourierTransform.Semiclassical.Window
open AlgorithmGate (NonGateBound)

private abbrev scheduleModel := StoredWordInput.model .empty

def inverseMeasurements (active : Nat) : ResourcePool (StoredWordInput.model .empty) :=
  ResourcePool.scale active (ResourcePool.singleton (resetMeasurementEvent .empty))

private lemma inverse_nonGate {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) :
    NonGateBound (liftedInverse (operations := BitWord.model)
      (services := .empty) (allowAllocation := true) ports) (inverseMeasurements active) := by
  unfold liftedInverse
  apply NonGateBound.embed
  intro event valid path
  have bound := ResourcePool.le_iff_count.mp
    (inverseCode_pool_le (operations := BitWord.model) (services := .empty) ports path) event
  have separate : event ≠ .gate .singleQubit := by
    intro same
    subst event
    exact valid
  rw [ResourcePool.count_add, ResourcePool.count_nsmul,
    ResourcePool.count_singleton_of_ne separate, Nat.mul_zero, zero_add] at bound
  exact bound

def windowCharge {w : Nat} (spec : ModulusSpec w) (high low : Nat) :
    ResourcePool scheduleModel :=
  let active := high + low + 1
  ResourcePool.scale active (oneScopedResetPool .empty) +
    (BankScopeProgramData.bankQueryPool spec low high + inverseMeasurements active)

/-- The active tail uses the same reset and inverse as a full window. -/
def windowPool {w total : Nat} (spec : ModulusSpec w) (index : WindowIndex total) :
    ResourcePool scheduleModel :=
  windowCharge spec (index.queryHighRemaining w) (index.queryLowWidth w)

private lemma window_bound {ctx : RuntimeCtx .quantum} {total w rows high low : Nat}
    {p : Sparse.Parameters} (data : BankScopeProgramData p w rows high low ctx)
    (reflection : WindowReflection w) (spec : ModulusSpec w)
    (ports : Ports ctx total (high + low + 1)) (output : CWriteRef ctx (.finite 2)) :
    let bank := data.bankWithScopedQueries .empty reflection
    NonGateBound ((actualWindowResetCode ports output .empty).seq (bank.seq
      (liftedInverse (operations := BitWord.model) (services := .empty)
        (allowAllocation := true) ports))) (windowCharge spec high low) :=
  (NonGateBound.of_pool (reset_window_pool_le ports output .empty)).seq
    ((data.bankWithScopedQueries_nonGate reflection spec).seq (inverse_nonGate ports))

private lemma retained_bound {ctx : RuntimeCtx .quantum} {w rows high low : Nat}
    {p : Sparse.Parameters} (data : BankScopeProgramData p w rows high low ctx)
    (reflection : WindowReflection w) (spec : ModulusSpec w) (n start : Nat)
    (fits : start + (high + low + 1) ≤ n) :
    let reset := retainedWindowReset data n start fits .empty
    let bank := (retainWindowBankData data n).bankWithScopedQueries .empty reflection
    let inverse := liftedInverse (operations := BitWord.model) (services := .empty)
      (allowAllocation := true) (retainedWindowPorts data n start fits)
    NonGateBound (reset.seq (bank.seq inverse)) (windowCharge spec high low) :=
  window_bound (retainWindowBankData data n) reflection spec (retainedWindowPorts data n start fits)
    (MeasurementCells.reference ctx 2 (2 * n + 1) 0)

lemma scheduled {ctx : RuntimeCtx .quantum} {total : Nat}
    (code : WindowIndex total → Circuit scheduleModel ctx ctx)
    (pool : WindowIndex total → ResourcePool scheduleModel)
    (bounded : ∀ index, NonGateBound (code index) (pool index))
    (indices : List (WindowIndex total)) :
    NonGateBound (sequenceCode code indices) (indices.map pool).sum := by
  induction indices with
  | nil =>
    rw [List.map_nil, List.sum_nil]
    exact NonGateBound.of_pool (fun _ => le_rfl)
  | cons head rest ih =>
    rw [List.map_cons, List.sum_cons]
    exact (bounded head).seq ih

variable (base : RuntimeCtx .quantum) (w s : Nat) (empty : base.quantumWires = [])
  (params : Sparse.Parameters) (within : Sparse.width params ≤ w)
  (odd : Sparse.modulus params % 2 = 1) (nontrivial : 1 < Sparse.modulus params)
  (reflection : WindowReflection w) (spec : ModulusSpec w)

lemma first_step (index : WindowIndex (s + 4)) :
    NonGateBound (scopedFirstStep base w s empty params within odd nontrivial .empty
      reflection index) (windowPool spec index) :=
  retained_bound (chronologicalBankProgramData base w s empty params within odd nontrivial index)
    reflection spec (s + 4) index.start (chronological_window_within index w)

lemma later_step (index : WindowIndex (s + 4)) :
    NonGateBound (scopedPaidStep base w s empty params within odd nontrivial .empty
      reflection index) (windowPool spec index) :=
  window_bound (retryWindowData base w s empty params within odd nontrivial index)
    reflection spec (retryWindowPorts base w s empty params within odd nontrivial index)
    (retryResetResult base w s empty)

end

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.NonGate
