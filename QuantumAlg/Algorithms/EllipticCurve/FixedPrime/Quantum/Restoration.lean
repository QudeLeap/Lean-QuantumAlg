/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Readout
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Boundary
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation.Corrections
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Accounting
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Initialization
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Resources.Classical
import all QuantumAlg.Components.Gates.ClassicalMask.WordPair
import all QuantumAlg.Core.Execution.Classical.Composition.Range
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization.Stored
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation.ResetMeasurementCount
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame

/-! # Accounting for the fresh offset, same-bank reset and original reloading -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost

open QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Boundary
open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Arithmetic.Point.Window.Query.Sparse.Source
open Arithmetic.Point.Window.Sampling.Recovery
open OffsetPoint.Runtime (offset_operations)

noncomputable section

lemma retry_draw_no_nonclassical {ctx : RuntimeCtx .quantum} {w scalarWidth : Nat}
    (services : ClassicalOracleModel) (input : CInputRef ctx (Input.shape w scalarWidth))
    (raw : CWriteRef ctx (PointEquality.RawPointShape w)) :
    NoNonclassicalEvents (OffsetPoint.Runtime.into (model := StoredWordInput.model services)
      input raw) := by
  intro event outside path
  apply Multiset.count_eq_zero.mpr
  intro present
  have bound := OffsetPoint.Runtime.into_pool_le (model := StoredWordInput.model services)
    input raw path
  obtain ⟨coordinate, equal⟩ := offset_operations w scalarWidth event
    (Multiset.mem_of_le bound present)
  exact outside coordinate equal

lemma full_reset_gate_bound {ctx : RuntimeCtx .quantum} {count : Nat}
    (physical : QubitLayout count) (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (result : CWriteRef ctx (.finite 2)) (services : ClassicalOracleModel)
    (focus : AlgorithmGate.Coordinate) :
    NativeGateBound focus (fullBankReset physical same result services)
      (singleGateLimit ctx.systemCount focus) := by
  intro path
  have bound := (ResourcePool.le_iff_count.mp (full_reset_pool_bound physical same result
    services path)) (scopedGateEvent services focus)
  cases focus <;> simpa [oneScopedResetPool, singleGateLimit, scopedGateEvent,
    resetMeasurementEvent] using bound

lemma full_reset_time_bound {ctx : RuntimeCtx .quantum} {count : Nat}
    (physical : QubitLayout count) (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (result : CWriteRef ctx (.finite 2)) (services : ClassicalOracleModel) :
    NativeTimeBound (fullBankReset physical same result services) ctx.systemCount :=
  full_reset_duration physical same result services

section Loader

variable {ctx : RuntimeCtx .quantum} {width : Nat} (bank : OwnedBank ctx)
  (physical : QubitLayout (Arithmetic.Point.Window.encoding width).width)
  (positions : Fin (width + width) ↪ Fin bank.count)
  (placement : ∀ index,
    physical.toQuantum.wire ((Arithmetic.Point.Window.Initialization.word width).bit index).wire =
      bank.layout.wire (positions index))
  (x y : CInputRef ctx (.unsignedWord width)) (services : ClassicalOracleModel)

lemma stored_loader_gates (focus : AlgorithmGate.Coordinate) :
    NativeGateBound focus
      (Arithmetic.Point.Window.Initialization.Stored.code bank physical positions placement x y
        services) (singleGateLimit (width + width) focus) := by
  intro path
  obtain ⟨selected, bounded, pool⟩ := Gate.ClassicalMask.WordPair.code_resourcePool bank physical
    (Arithmetic.Point.Window.Initialization.word width) positions placement x y services path
  have equal := congrArg (ResourcePool.count (scopedGateEvent services focus)) pool
  exact equal.trans_le (loader_pool_gate_bound services focus (width + width) selected bounded)

lemma stored_loader_time :
    NativeTimeBound
      (Arithmetic.Point.Window.Initialization.Stored.code bank physical positions placement x y
        services) 1 :=
  Gate.ClassicalMask.WordPair.code_quantumTime_le bank physical
    (Arithmetic.Point.Window.Initialization.word width) positions placement x y services

end Loader

lemma single_gate_add (left right : Nat) (focus : AlgorithmGate.Coordinate) :
    singleGateLimit left focus + singleGateLimit right focus =
      singleGateLimit (left + right) focus := by
  cases focus <;> simp [singleGateLimit]

section Restart

variable {ctx : RuntimeCtx .quantum} {width scalarWidth : Nat} (bank : OwnedBank ctx)
  (physical : QubitLayout (Arithmetic.Point.Window.encoding width).width)
  (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (positions : Fin (width + width) ↪ Fin bank.count)
  (placement : ∀ index,
    physical.toQuantum.wire ((Arithmetic.Point.Window.Initialization.word width).bit index).wire =
      bank.layout.wire (positions index))
  (input : CInputRef ctx (Input.shape width scalarWidth))
  (raw : CWriteRef ctx (PointEquality.RawPointShape width)) (result : CWriteRef ctx (.finite 2))
  (services : ClassicalOracleModel)

/-- The fresh offset and the paid reload add no measurements to the full-bank reset. -/
private lemma restart_measurements :
    let code := restartSameBank bank physical same positions placement input raw result services
    ∀ path : code.Path, resetMeasurements code path = ctx.systemCount := by
  intro code path
  let draw := OffsetPoint.Runtime.into (model := StoredWordInput.model services) input raw
  let reset := fullBankReset physical same result services
  let load := Arithmetic.Point.Window.Initialization.Stored.code bank physical positions placement
    (restartX raw) (restartY raw) services
  let event := resetMeasurementEvent services
  have first := retry_draw_no_nonclassical services input raw event
    (fun _ impossible => nomatch impossible) path.1
  have cleared := fullBankReset_measurement_count physical same result services path.2.1
  obtain ⟨selected, _, pool⟩ := Gate.ClassicalMask.WordPair.code_resourcePool bank physical
    (Arithmetic.Point.Window.Initialization.word width) positions placement
    (restartX raw) (restartY raw) services path.2.2
  have last := (congrArg (ResourcePool.count event) pool).trans
    (loader_pool_measurements services (width + width) selected)
  have suffix := (Circuit.resourcePool_count_seq reset load event path.2).trans
    (congrArg₂ Nat.add cleared last)
  exact (Circuit.resourcePool_count_seq draw (reset.seq load) event path).trans
    ((congrArg₂ Nat.add first suffix).trans (Nat.zero_add _))

lemma restart_native_gates (focus : AlgorithmGate.Coordinate) :
    NativeGateBound focus (restartSameBank bank physical same positions placement input raw result
      services) (singleGateLimit (ctx.systemCount + (width + width)) focus) := by
  let draw := OffsetPoint.Runtime.into (model := StoredWordInput.model services) input raw
  let reset := fullBankReset physical same result services
  let load := Arithmetic.Point.Window.Initialization.Stored.code bank physical positions placement
    (restartX raw) (restartY raw) services
  have drawZero := nonclassical_zero_gate draw (retry_draw_no_nonclassical services input raw) focus
  have resetBound := full_reset_gate_bound physical same result services focus
  have loadBound := stored_loader_gates bank physical positions placement
    (restartX raw) (restartY raw) services focus
  exact gate_bound_of_limit_eq ((Nat.zero_add _).trans (single_gate_add _ _ focus))
    (gate_bound_seq focus draw (reset.seq load) drawZero
      (gate_bound_seq focus reset load resetBound loadBound))

lemma restart_native_time :
    NativeTimeBound (restartSameBank bank physical same positions placement input raw result
      services) (ctx.systemCount + 1) := by
  let draw := OffsetPoint.Runtime.into (model := StoredWordInput.model services) input raw
  let reset := fullBankReset physical same result services
  let load := Arithmetic.Point.Window.Initialization.Stored.code bank physical positions placement
    (restartX raw) (restartY raw) services
  have drawZero : NativeTimeBound draw 0 := fun path =>
    (nonclassical_zero_time draw (retry_draw_no_nonclassical services input raw) path).le
  have resetBound := full_reset_time_bound physical same result services
  have loadBound := stored_loader_time bank physical positions placement
    (restartX raw) (restartY raw) services
  exact time_bound_of_limit_eq (Nat.zero_add _) (time_bound_seq draw (reset.seq load) drawZero
    (time_bound_seq reset load resetBound loadBound))

end Restart

lemma retry_load_measurements (base : RuntimeCtx .quantum) (w s : Nat)
    (empty : base.quantumWires = []) (services : ClassicalOracleModel)
    (input : CInputRef base (Input.shape w s)) :
    let code := retryLoad base w s empty services input
    ∀ path : code.Path, resetMeasurements code path =
      (RetryContext base w s empty).systemCount := by
  let bank := retryOwnedBank base w s empty
  let physical := Arithmetic.Point.Window.Factory.Prepared.layout w
  let bankEq := (retryOwnedBank_layout base w s empty).symm
  exact restart_measurements bank physical (retryPhysicalWires base w s empty)
    (@retry_load_positions _ w bank physical bankEq)
    (@retry_load_placement _ w bank physical bankEq)
    (retryBorrowedInput base w s empty input) (retryRawWrite base w s empty)
    (retryResetResult base w s empty) services

/-- Packing the checked output is classical, so the final reset is the only readout. -/
lemma retry_terminal_measurements (base : RuntimeCtx .quantum) (w s : Nat)
    (empty : base.quantumWires = []) (services : ClassicalOracleModel) :
    let reset := fullBankReset (Arithmetic.Point.Window.Factory.Prepared.layout w)
      (retryPhysicalWires base w s empty) (retryResetResult base w s empty) services
    let pack := packCheckedOutput services (retryVerification base w s empty)
    ∀ path : (reset.seq pack).Path, resetMeasurements (reset.seq pack) path =
      (RetryContext base w s empty).systemCount := by
  intro reset pack path
  let event := resetMeasurementEvent services
  have cleared := fullBankReset_measurement_count
    (Arithmetic.Point.Window.Factory.Prepared.layout w) (retryPhysicalWires base w s empty)
    (retryResetResult base w s empty) services path.1
  obtain ⟨coordinate, trace⟩ :=
    pack_checked_trace services (retryVerification base w s empty) path.2
  have last : resetMeasurements pack path.2 = 0 := by
    change ResourcePool.count event (ResourcePool.ofList
      ((packCheckedOutput services (retryVerification base w s empty)).eventTrace path.2)) = 0
    rw [trace, ResourcePool.ofList_cons, ResourcePool.ofList_nil, add_zero]
    have noPack : event ≠ .classicalOperation coordinate := fun impossible => nomatch impossible
    exact ResourcePool.count_singleton_of_ne noPack 1
  exact (Circuit.resourcePool_count_seq reset pack event path).trans
    (congrArg₂ Nat.add cleared last)

lemma actual_retry_load_bounds (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
    (empty : base.quantumWires = []) (services : ClassicalOracleModel)
    (input : CInputRef base (Input.shape capacity scalarWidth)) :
    let code := retryLoad base capacity scalarWidth empty services input
    let systems := (RetryContext base capacity scalarWidth empty).systemCount
    (∀ focus, NativeGateBound focus code (singleGateLimit (systems + (capacity + capacity))
      focus)) ∧ NativeTimeBound code (systems + 1) := by
  let bank := retryOwnedBank base capacity scalarWidth empty
  let physical := Arithmetic.Point.Window.Factory.Prepared.layout capacity
  let bankEq := (retryOwnedBank_layout base capacity scalarWidth empty).symm
  let positions := @retry_load_positions _ capacity bank physical bankEq
  let placement := @retry_load_placement _ capacity bank physical bankEq
  let raw := retryRawWrite base capacity scalarWidth empty
  let resetResult := retryResetResult base capacity scalarWidth empty
  let borrowed := retryBorrowedInput base capacity scalarWidth empty input
  let same := retryPhysicalWires base capacity scalarWidth empty
  constructor
  · intro focus
    exact restart_native_gates bank physical same positions placement borrowed raw resetResult
      services focus
  · exact restart_native_time bank physical same positions placement borrowed raw resetResult
      services

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost
