/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.Column
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Head
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase.Geometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.MeasuredColumnNormal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Native.Measured
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.RawNative
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Prefix
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Actual
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.AffineGeometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.GeometryAt
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Paired.Kernel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.ActionFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Cut
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Measured.AtCut
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Measured.Core
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Geometry.Bases
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Geometry.Stop.AtBasis
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Measured.Action.WithStop
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Inputs

/-! # Apply the named stop certificate at the original native retry cut -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def transport_measured_action_stop {R : Register}
    {initialClear finalClear : R.Index → R.Index} {initialNative finalNative : R.Index}
    (sameClear : initialClear = finalClear) (sameNative : initialNative = finalNative)
    (actual : MeasuredActionAtNativeBasis R initialClear initialNative) :
    MeasuredActionAtNativeBasis R finalClear finalNative :=
  let sameStop := (congrFun sameClear initialNative).trans (congrArg finalClear sameNative)
  @MeasuredActionAtNativeBasis.mk R finalClear finalNative actual.action
    (actual.stopMatches.trans sameStop)


variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register)

private def retry_native_stop_clear_from_inputs
    (position : ChronologicalPosition scalarWidth) :
    (RetryNativeMeasuredRegister base capacity scalarWidth empty Reference).Index →
    (RetryNativeMeasuredRegister base capacity scalarWidth empty Reference).Index :=
  let inputs := retry_native_column_inputs_at base capacity scalarWidth empty params within odd
    nontrivial position
  clearMeasuredDigit inputs.ports (PairedExecutionReference scalarWidth Reference)

private def retry_native_stop_declared_clear
    (position : ChronologicalPosition scalarWidth) :
    (RetryNativeMeasuredRegister base capacity scalarWidth empty Reference).Index →
    (RetryNativeMeasuredRegister base capacity scalarWidth empty Reference).Index :=
  let ports := retry_affine_ports base capacity scalarWidth empty params within odd
    nontrivial position
  clearMeasuredDigit ports (PairedExecutionReference scalarWidth Reference)

private lemma retry_native_stop_clear_from_inputs_eq
    (position : ChronologicalPosition scalarWidth) :
    @retry_native_stop_clear_from_inputs base capacity scalarWidth empty params within odd
      nontrivial Reference position =
    @retry_native_stop_declared_clear base capacity scalarWidth empty params within odd
      nontrivial Reference position := by
  let R := RetryNativeMeasuredRegister base capacity scalarWidth empty Reference
  let cleared := @retry_native_stop_declared_clear base capacity scalarWidth empty params
    within odd nontrivial Reference position
  dsimp only [retry_native_stop_clear_from_inputs, retry_native_column_inputs_at,
    bind_retry_native_column_inputs, retry_native_stop_declared_clear]
  exact @Eq.refl (R.Index → R.Index) cleared

private def native_basis_from_columns
    {params : Arithmetic.Sparse.Parameters} {capacity total before later scalarWidth : Nat}
    {outer : RuntimeCtx .quantum} {S : Register}
    (inputs : RetryNativeColumnInputs params capacity total before later outer S)
    (services : ClassicalOracleModel) (Reference : Register)
    (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (reference : (S.prod Reference).Index) :=
  let Ref := S.prod Reference
  let scope := @paid_inserted_frame_register outer capacity inputs.high inputs.low services Ref
  let native := affine_native_result_basis inputs.bank inputs.ports inputs.coordinates
    Reference data reference
  cast (congrArg Register.Index scope.symm) native

private def retry_native_stop_basis_from_inputs
    (data : OriginalAffineColumnInputs params capacity scalarWidth) (external : Reference.Index) :
    (RetryNativeMeasuredRegister base capacity scalarWidth empty Reference).Index :=
  let inputs := retry_native_column_inputs_at base capacity scalarWidth empty params within odd
    nontrivial data.position
  native_basis_from_columns inputs services Reference data
    (original_affine_cut_reference data Reference external)

private lemma retry_native_stop_basis_from_inputs_eq
    (data : OriginalAffineColumnInputs params capacity scalarWidth) (external : Reference.Index) :
    @retry_native_stop_basis_from_inputs base capacity scalarWidth empty params within odd
      nontrivial services Reference data external =
    @retry_native_outer_basis_at_cut base capacity scalarWidth empty params within odd
      nontrivial services Reference data external := by
  dsimp only [retry_native_stop_basis_from_inputs, native_basis_from_columns,
    retry_native_column_inputs_at,
    bind_retry_native_column_inputs, retry_native_outer_basis_at_cut,
    measured_native_basis_of_geometry, retry_native_field_geometry_at_cut,
    actual_retry_affine_geometry, affine_geometry_for_window_ports, affine_egress_columns]

private def RetryNativeDeclaredStopResult
    (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (external : Reference.Index) : Type :=
  let R := RetryNativeMeasuredRegister base capacity scalarWidth empty Reference
  let cleared := @retry_native_stop_declared_clear base capacity scalarWidth empty params
    within odd nontrivial Reference data.position
  let native := @retry_native_outer_basis_at_cut base capacity scalarWidth empty params
    within odd nontrivial services Reference data external
  MeasuredActionAtNativeBasis R cleared native

variable (data : OriginalAffineColumnInputs params capacity scalarWidth)
  {History : Type} [historyFinite : Fintype History]
  (state : ActualPairedRetryState base capacity scalarWidth empty services Reference History)
  (clear : RetryPairedWindowClear base capacity scalarWidth empty params within odd nontrivial
    data.position services Reference state)
  (external : Reference.Index)
  (entry : AffinePointNativeRecord (outer := RetryContext base capacity scalarWidth empty)
    services History)

variable
  (point : RetryNativePointAtCut base capacity scalarWidth empty params within odd
    nontrivial services data.position)
  (readout : RetryNativeCertifiedReadoutAtCut capacity scalarWidth data.position)
  (admitted : @RetryNativeActionDomain base capacity scalarWidth empty params within odd
    nontrivial services environment Reference data History historyFinite state clear
    external entry)

private def retry_native_input_stop_at_frame :=
  let position := data.position
  let total := Nat.add scalarWidth 4
  let cutoff := @chronologicalIndex total position
  let high := cutoff.queryHighRemaining capacity
  let low := cutoff.queryLowWidth capacity
  let outer := RetryContext base capacity scalarWidth empty
  let before := retry_native_before_cut scalarWidth position
  let later := retry_native_after_cut scalarWidth position
  let source := PairedWindowSource total
  let bank := retry_affine_bank base capacity scalarWidth empty params within odd nontrivial
    position
  let ports := retry_native_cut_ports base capacity scalarWidth empty params within odd
    nontrivial position
  let coordinates := retry_native_cut_coordinates capacity scalarWidth position
  let scratch := retryResetResult base capacity scalarWidth empty
  let reference := original_affine_cut_reference data Reference external
  @measured_action_with_stop_at_affine_basis params capacity _ high low total before later
    scalarWidth outer bank ports scratch source coordinates services environment Reference
    History historyFinite state clear data reference entry

private def retry_native_declared_stop_at_frame :
    @RetryNativeDeclaredStopResult base capacity scalarWidth empty params within odd
      nontrivial services Reference data external :=
  let actual := @retry_native_input_stop_at_frame base capacity scalarWidth empty params within
    odd nontrivial services environment Reference data History historyFinite state clear external
    entry point readout admitted
  let clearEq := @retry_native_stop_clear_from_inputs_eq base capacity scalarWidth empty params
    within odd nontrivial Reference data.position
  let nativeEq := @retry_native_stop_basis_from_inputs_eq base capacity scalarWidth empty params
    within odd nontrivial services Reference data external
  transport_measured_action_stop clearEq nativeEq actual

private def retry_native_action_stop_frame_at :
    RetryNativePointAtCut base capacity scalarWidth empty params within odd
      nontrivial services data.position →
    RetryNativeCertifiedReadoutAtCut capacity scalarWidth data.position →
    @RetryNativeActionDomain base capacity scalarWidth empty params within odd
      nontrivial services environment Reference data History historyFinite state clear
      external entry →
    @RetryNativeDeclaredStopResult base capacity scalarWidth empty params within odd
      nontrivial services Reference data external :=
  @retry_native_declared_stop_at_frame base capacity scalarWidth empty params within odd
    nontrivial services environment Reference data History historyFinite state clear external
    entry

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
