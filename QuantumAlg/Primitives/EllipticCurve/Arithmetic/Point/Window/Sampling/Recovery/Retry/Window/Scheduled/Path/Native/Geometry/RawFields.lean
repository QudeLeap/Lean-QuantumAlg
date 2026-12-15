/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.ActualBankBlocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.Column
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Head
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Actual.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase.Geometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.MeasuredColumnNormal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Native.Measured
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Phase.Stores
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.RawNative
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Actual
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.AffineGeometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.GeometryAt
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Paired.Kernel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.ActionFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Cut
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Geometry.Bases
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Geometry.Stop.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Measured.AtCut
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Measured.Core
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Ports
import all QuantumAlg.Primitives.QFT.Semiclassical.Execution.Geometry

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Measured.Action.Raw.Fields

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Inputs
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Measured.Action.Raw.View
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Measured.Action.Raw.AtBasis

/-! # The raw operator and paid-record coefficient of the native action -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private structure RawViewStopCertificate (R : QuantumAlg.Register) (view : MeasuredActionRawView R)
    (target : R.Index) : Prop where
  stopped : view.action.stop = target

private lemma stop_at_released_index {Index : Type}
    (observed actual native released : Index) (clearing : Index → Index)
    (sameAction : observed = actual) (inputStop : actual = clearing native)
    (sameBasis : released = native) : observed = clearing released :=
  let reversed := @Eq.symm Index released native sameBasis
  let moved := @congrArg Index Index native released clearing reversed
  let cleared := @Eq.trans Index actual (clearing native) (clearing released) inputStop moved
  @Eq.trans Index observed actual (clearing released) sameAction cleared

private lemma raw_view_stop_certificate {R : QuantumAlg.Register} (view : MeasuredActionRawView R)
    {clearing : R.Index → R.Index} {native : R.Index}
    (selected : MeasuredActionAtNativeBasis R clearing native) (released : R.Index)
    (sameAction : view.action = selected.action) (sameBasis : released = native) :
    RawViewStopCertificate R view (clearing released) :=
  let measuredStop := @MeasuredActionProof.stop R
  let observed := @MeasuredActionRawView.action R view
  let actual := selected.action
  let sameStop := @congrArg (MeasuredActionProof R) R.Index observed actual measuredStop sameAction
  let cleared := @stop_at_released_index R.Index (measuredStop observed) (measuredStop actual)
    native released clearing sameStop selected.stopMatches sameBasis
  @RawViewStopCertificate.mk R view (clearing released) cleared

private lemma raw_view_stop_under_clear {R : QuantumAlg.Register} (view : MeasuredActionRawView R)
    {inputClear finalClear : R.Index → R.Index} (released : R.Index)
    (sameClear : inputClear = finalClear)
    (stopped : RawViewStopCertificate R view (inputClear released)) :
    view.action.stop = finalClear released :=
  stopped.stopped.trans (congrFun sameClear released)

private structure RawViewCheckedStop (R : QuantumAlg.Register) where
  view : MeasuredActionRawView R
  stop : R.Index
  stopped : view.action.stop = stop

private def raw_view_input_clear_for_indexed_inputs
    {params : Arithmetic.Sparse.Parameters} {capacity total before later : Nat}
    {outer : RuntimeCtx .quantum} {S : QuantumAlg.Register}
    (inputs : RetryNativeColumnInputs params capacity total before later outer S)
    (Reference : QuantumAlg.Register) :
    let R := outer.register.prod (S.prod Reference)
    R.Index → R.Index :=
  @clearMeasuredDigit outer total (seedActiveWidth inputs.high inputs.low) inputs.ports
    (S.prod Reference)

private def RawViewStopAssembler (R : QuantumAlg.Register) (stop : R.Index) : Type :=
  (view : MeasuredActionRawView R) → RawViewStopCertificate R view stop → RawViewCheckedStop R

private def checked_stop_after_clear {R : QuantumAlg.Register}
    (inputClear declaredClear : R.Index → R.Index) (released : R.Index)
    (sameClear : inputClear = declaredClear) : RawViewStopAssembler R (inputClear released) :=
  fun view certificate =>
    let stopped := @raw_view_stop_under_clear R view inputClear declaredClear released
      sameClear certificate
    @RawViewCheckedStop.mk R view (declaredClear released) stopped

section

attribute [local irreducible] native_measure_affine_domain measured_action_at_affine_cut
  affine_native_result_basis

private def measured_action_stop_for_indexed_inputs
    {params : Arithmetic.Sparse.Parameters} {capacity total before later scalarWidth : Nat}
    {outer : RuntimeCtx .quantum} {S : QuantumAlg.Register}
    (inputs : RetryNativeColumnInputs params capacity total before later outer S) :=
  @measured_action_with_stop_at_affine_basis params capacity inputs.rows inputs.high inputs.low
    total before later scalarWidth outer inputs.bank inputs.ports inputs.scratch S
    inputs.coordinates

private def raw_view_after_released_basis_checked_stop
    {params : Arithmetic.Sparse.Parameters} {capacity total before later scalarWidth : Nat}
    {outer : RuntimeCtx .quantum} {S : QuantumAlg.Register}
    (inputs : RetryNativeColumnInputs params capacity total before later outer S)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : QuantumAlg.Register) {History : Type} [historyFinite : Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (inputs.ports.wires bit) 0 state)
    (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (reference : (S.prod Reference).Index)
    (entry : AffinePointNativeRecord (outer := outer) services History)
    (released : (outer.register.prod (S.prod Reference)).Index)
    (same : @RawViewReleasedBasisAgreement params capacity total before later scalarWidth outer S
      inputs services Reference data reference released)
    (finish : RawViewStopAssembler (outer.register.prod (S.prod Reference))
      (@raw_view_input_clear_for_indexed_inputs params capacity total before later outer S
        inputs Reference released))
    (point : AffinePointNativeOutcome inputs.bank services)
    (bits : Bits (seedActiveWidth inputs.high inputs.low))
    (certified : @raw_view_domain_for_indexed_inputs params capacity total before later scalarWidth
      outer S inputs services environment Reference History historyFinite state clear data
      reference entry) :=
  let Ref := S.prod Reference
  let R := outer.register.prod Ref
  let atInputs := @measured_action_stop_for_indexed_inputs params capacity total before later
    scalarWidth outer S inputs
  let selected := @atInputs services environment Reference History historyFinite state clear data
    reference entry point bits certified
  let view := @raw_view_after_released_basis params capacity total before later scalarWidth
    outer S inputs services environment Reference History historyFinite state clear data
    reference entry released same point bits certified
  let certifiedStop := @raw_view_stop_certificate R view _ _ selected released
    (@Eq.refl (MeasuredActionProof R) selected.action) same
  finish view certifiedStop

end

private def checked_raw_view_stop_at_widths
    (params : Arithmetic.Sparse.Parameters) (capacity total before later scalarWidth : Nat) :=
  @raw_view_after_released_basis_checked_stop params capacity total before later scalarWidth

private def checked_raw_view_stop_for_indexed_inputs
    {params : Arithmetic.Sparse.Parameters} {capacity total before later scalarWidth : Nat}
    {outer : RuntimeCtx .quantum} {S : QuantumAlg.Register}
    (inputs : RetryNativeColumnInputs params capacity total before later outer S) :=
  let atWidths := @checked_raw_view_stop_at_widths params capacity total before later scalarWidth
  @atWidths outer S inputs

private lemma retry_native_indexed_input_clear_eq_declared
    (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
    (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
    (within : Nat.le (Arithmetic.Sparse.width params) capacity)
    (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
    (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
    (Reference : QuantumAlg.Register) (position : ChronologicalPosition scalarWidth) :
    let total := Nat.add scalarWidth 4
    let outer := RetryContext base capacity scalarWidth empty
    let source := PairedWindowSource total
    let before := retry_native_before_cut scalarWidth position
    let later := retry_native_after_cut scalarWidth position
    let inputs := retry_native_column_inputs_at base capacity scalarWidth empty params within odd
      nontrivial position
    @raw_view_input_clear_for_indexed_inputs params capacity total before later outer source
      inputs Reference =
    @retry_native_stop_declared_clear base capacity scalarWidth empty params within odd
      nontrivial Reference position :=
  @retry_native_stop_clear_from_inputs_eq base capacity scalarWidth empty params within odd
    nontrivial Reference position

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)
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
    nontrivial services environment Reference data History historyFinite state clear external entry)

attribute [local irreducible] native_measure_affine_domain

private def released_raw_basis_at_cut :
    (RetryNativeMeasuredRegister base capacity scalarWidth empty Reference).Index :=
  let geometry := @retry_native_field_geometry_at_cut base capacity scalarWidth empty params
    within odd nontrivial services Reference data external
  geometry.released.native

private lemma released_raw_basis_eq_input :
    @released_raw_basis_at_cut base capacity scalarWidth empty params within odd nontrivial
      services Reference data external =
    @retry_native_stop_basis_from_inputs base capacity scalarWidth empty params within odd
      nontrivial services Reference data external :=
  let sameReleased := @retry_native_geometry_released_basis_at_cut base capacity scalarWidth
    empty params within odd nontrivial services Reference data external
  let sameInput := @retry_native_stop_basis_from_inputs_eq base capacity scalarWidth empty
    params within odd nontrivial services Reference data external
  sameReleased.trans sameInput.symm

private def retry_native_raw_view_at_cut :=
  let position := data.position
  let total := Nat.add scalarWidth 4
  let outer := RetryContext base capacity scalarWidth empty
  let source := PairedWindowSource total
  let before := retry_native_before_cut scalarWidth position
  let later := retry_native_after_cut scalarWidth position
  let inputs := retry_native_column_inputs_at base capacity scalarWidth empty params within odd
    nontrivial position
  let reference := original_affine_cut_reference data Reference external
  let released := @released_raw_basis_at_cut base capacity scalarWidth empty params within odd
    nontrivial services Reference data external
  let same := @released_raw_basis_eq_input base capacity scalarWidth empty params within odd
    nontrivial services Reference data external
  @raw_view_after_released_basis params capacity total before later scalarWidth outer source inputs
    services environment Reference History historyFinite state clear data reference entry
    released same

private def retry_native_checked_raw_view_stop_at_cut :=
  let position := data.position
  let total := Nat.add scalarWidth 4
  let outer := RetryContext base capacity scalarWidth empty
  let source := PairedWindowSource total
  let before := retry_native_before_cut scalarWidth position
  let later := retry_native_after_cut scalarWidth position
  let inputs := retry_native_column_inputs_at base capacity scalarWidth empty params within odd
    nontrivial position
  let reference := original_affine_cut_reference data Reference external
  let released := @released_raw_basis_at_cut base capacity scalarWidth empty params within odd
    nontrivial services Reference data external
  let same := @released_raw_basis_eq_input base capacity scalarWidth empty params within odd
    nontrivial services Reference data external
  let atInputs := @checked_raw_view_stop_for_indexed_inputs params capacity total before later
    scalarWidth outer source inputs
  let atEntry := @atInputs services environment Reference History historyFinite state clear data
    reference entry
  let atReleased := atEntry released same
  let R := outer.register.prod (source.prod Reference)
  let inputClear := @raw_view_input_clear_for_indexed_inputs params capacity total before later
    outer source inputs Reference
  let declaredClear := @retry_native_stop_declared_clear base capacity scalarWidth empty params
    within odd nontrivial Reference position
  let sameClear := @retry_native_indexed_input_clear_eq_declared base capacity scalarWidth empty
    params within odd nontrivial Reference position
  let finish := @checked_stop_after_clear R inputClear declaredClear released sameClear
  atReleased finish


end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
