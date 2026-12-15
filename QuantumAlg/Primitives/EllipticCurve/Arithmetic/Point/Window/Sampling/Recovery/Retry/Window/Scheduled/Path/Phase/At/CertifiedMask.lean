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
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Measured.AtCut
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Measured.Core
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Ports
import all QuantumAlg.Primitives.QFT.Semiclassical.Execution.Geometry

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Measured.Action.Raw.Fields

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Inputs

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Measured.Action.Raw.View

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Raw.View.FieldProjection

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Phase.WithOriginalAmplitude
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.ActionFieldsAtMask
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Phase.FromMeasuredLaw

/-! # Assemble one original scheduled phase without a dependent law argument -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] native_measure_affine_domain raw_fed_measured_window_blocks
  affine_native_result_basis

-- The measured action fields and protected reads share the mask from the certified view.
private def read_phase_of_corresponding_action {R : Register}
    {operator : HilbertOperator R} {source finish : R.Index} {coefficient : ℂ}
    {matching kept : Prop} {result : Sort _} (action : MeasuredActionProof R)
    (fields : PLift (action.operator = operator ∧ action.coefficient = coefficient))
    (consume : matching → kept → PointColumnAction operator source finish coefficient → result) :=
  fun (agree : matching) (starts : action.start = source) (stops : action.stop = finish)
      (preserved : kept) =>
    consume agree preserved (measured_action_law_at_named_fields action fields.down.1 starts
      stops fields.down.2)

variable
    {params : Arithmetic.Sparse.Parameters} {capacity total before later scalarWidth : Nat}
    {outer : RuntimeCtx .quantum} {S : Register}
    (inputs : RetryNativeColumnInputs params capacity total before later outer S)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (inputs.ports.wires bit) 0 state)
    (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (reference : (S.prod Reference).Index)
    (code : Circuit (Call.Control.model services) outer outer true)

private def selected_head := rawFedSourceHead inputs.bank inputs.ports inputs.scratch
  inputs.coordinates services environment Reference

private def current_native_domain :=
  @native_measure_affine_domain params capacity inputs.rows inputs.high inputs.low
    total before later scalarWidth outer inputs.bank inputs.ports inputs.scratch S
    inputs.coordinates services environment Reference History historyFinite state clear data
    reference

variable
    (codeSame : (@selected_head params capacity total before later outer S inputs services
      environment Reference).code = code)
    (position : Fin (completedWindowCount total))
    (cuts : ScheduledPhasePorts capacity position inputs.ports)
    (entry : AffinePointNativeRecord (outer := outer) services History)

variable
    (point : AffinePointNativeOutcome inputs.bank services)
    (bits : Bits (seedActiveWidth inputs.high inputs.low))
    (certified : @current_native_domain params capacity total before later scalarWidth outer S
      inputs services environment Reference History historyFinite state clear data reference
      entry)

variable
    (geometry : @AffinePhaseGeometry outer total (seedActiveWidth inputs.high inputs.low)
      inputs.ports (S.prod Reference))
    (released : @RawViewReleasedBasisAgreement params capacity total before later scalarWidth
      outer S inputs services Reference data reference
      (@measured_native_basis_of_geometry outer total (seedActiveWidth inputs.high inputs.low)
        inputs.ports (S.prod Reference) geometry))

private def mask_action :=
  let basis := @measured_native_basis_of_geometry outer total
    (seedActiveWidth inputs.high inputs.low) inputs.ports (S.prod Reference) geometry
  let view := @raw_view_at_native_inputs params capacity total before later scalarWidth outer S
    inputs services environment Reference History historyFinite state clear data reference entry
    point bits certified basis released
  view.action

private def mask_action_fields :=
  let basis := @measured_native_basis_of_geometry outer total
    (seedActiveWidth inputs.high inputs.low) inputs.ports (S.prod Reference) geometry
  @raw_action_fields_at_same_mask params capacity total before later scalarWidth outer S
    inputs services environment Reference History historyFinite state clear data reference
    entry point bits certified basis released

private def raw_phase_at_certified_native_mask :=
  let action := @mask_action params capacity total before later scalarWidth outer S
    inputs services environment Reference History historyFinite state clear data reference
    entry point bits certified geometry released
  let fields := @mask_action_fields params capacity total before later scalarWidth outer S
    inputs services environment Reference History historyFinite state clear data reference
    entry point bits certified geometry released
  let phase := @raw_fed_phase_with_original_amplitude_at_inputs params capacity total before
    later outer S inputs services environment (original_field_specification data) Reference
    History historyFinite state clear code codeSame position cuts entry
  fun original maskSame => read_phase_of_corresponding_action action
    (fields original maskSame) (phase original geometry)

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
