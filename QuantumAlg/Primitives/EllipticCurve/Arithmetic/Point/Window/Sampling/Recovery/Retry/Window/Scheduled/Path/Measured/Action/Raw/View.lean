/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Measured.Action.Raw.Fields
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Inputs

/-! # The fixed raw operator and paid scalar as one measured action view -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] native_measure_affine_domain raw_fed_measured_window_blocks
  affine_native_result_basis

private structure MeasuredActionRawView (R : Register) where
  action : MeasuredActionProof R
  raw : HilbertOperator R
  weight : ℂ
  rawMatches : action.operator = raw
  weightMatches : action.coefficient = weight

private def RawViewReleasedBasisAgreement
    {params : Arithmetic.Sparse.Parameters} {capacity total before later scalarWidth : Nat}
    {outer : RuntimeCtx .quantum} {S : Register}
    (inputs : RetryNativeColumnInputs params capacity total before later outer S)
    (services : ClassicalOracleModel) (Reference : Register)
    (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (reference : (S.prod Reference).Index)
    (released : (outer.register.prod (S.prod Reference)).Index) : Prop :=
  let frame := @paid_inserted_frame_register outer capacity inputs.high inputs.low services
    (S.prod Reference)
  let target := affine_native_result_basis inputs.bank inputs.ports inputs.coordinates
    Reference data reference
  released = cast (congrArg Register.Index frame.symm) target

private def view_after_release {R : Register} {raw : HilbertOperator R}
    (weights : R.Index → ℂ) {native released : R.Index}
    (fields : MeasuredActionRawFields R raw (weights native)) (same : released = native) :
    MeasuredActionRawView R :=
  let aligned := @measured_action_weight_at_released_basis R raw weights native released fields same
  @MeasuredActionRawView.mk R fields.action raw (weights released) fields.rawMatches aligned.down

private def view_weight_at_native_inputs
    {params : Arithmetic.Sparse.Parameters} {capacity total before later scalarWidth : Nat}
    {outer : RuntimeCtx .quantum} {S : Register}
    (inputs : RetryNativeColumnInputs params capacity total before later outer S)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (inputs.ports.wires bit) 0 state)
    (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (entry : AffinePointNativeRecord (outer := outer) services History)
    (point : AffinePointNativeOutcome inputs.bank services)
    (bits : Bits (seedActiveWidth inputs.high inputs.low)) :=
  let Ref := S.prod Reference
  let spec := original_field_specification data
  let store := actual_paid_phase_record_stores inputs.bank inputs.ports inputs.scratch
    inputs.coordinates services environment spec Reference state clear entry
      (@Prod.mk (AffinePointNativeOutcome inputs.bank services)
        (Bits (seedActiveWidth inputs.high inputs.low)) point bits)
  @paid_weight_at_native_basis outer total _ Ref inputs.ports store.paid bits
    (Inputs.originalPointWordAmplitude capacity)

private def raw_fields_at_native_inputs
    {params : Arithmetic.Sparse.Parameters} {capacity total before later scalarWidth : Nat}
    {outer : RuntimeCtx .quantum} {S : Register}
    (inputs : RetryNativeColumnInputs params capacity total before later outer S)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (inputs.ports.wires bit) 0 state)
    (data : OriginalAffineColumnInputs params capacity scalarWidth) :=
  @measured_action_raw_fields_at_affine_basis params capacity inputs.rows inputs.high inputs.low
    total before later scalarWidth outer inputs.bank inputs.ports inputs.scratch
    S inputs.coordinates services environment Reference History historyFinite state clear data

private def raw_view_at_native_inputs
    {params : Arithmetic.Sparse.Parameters} {capacity total before later scalarWidth : Nat}
    {outer : RuntimeCtx .quantum} {S : Register}
    (inputs : RetryNativeColumnInputs params capacity total before later outer S)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (inputs.ports.wires bit) 0 state)
    (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (reference : (S.prod Reference).Index)
    (entry : AffinePointNativeRecord (outer := outer) services History)
    (point : AffinePointNativeOutcome inputs.bank services)
    (bits : Bits (seedActiveWidth inputs.high inputs.low))
    (certified : @native_measure_affine_domain params capacity inputs.rows inputs.high inputs.low
      total before later scalarWidth outer inputs.bank inputs.ports inputs.scratch S
      inputs.coordinates services environment Reference History historyFinite state clear data
      reference entry)
    (released : (outer.register.prod (S.prod Reference)).Index)
    (same : RawViewReleasedBasisAgreement inputs services Reference data reference released) :
    MeasuredActionRawView (outer.register.prod (S.prod Reference)) :=
  let weights := @view_weight_at_native_inputs params capacity total before later scalarWidth
    outer S inputs services environment Reference History historyFinite state clear data entry
    point bits
  let fields := @raw_fields_at_native_inputs params capacity total before later scalarWidth
    outer S inputs services environment Reference History historyFinite state clear data
    reference entry point bits certified
  @view_after_release (outer.register.prod (S.prod Reference)) _ weights _ released fields same

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
