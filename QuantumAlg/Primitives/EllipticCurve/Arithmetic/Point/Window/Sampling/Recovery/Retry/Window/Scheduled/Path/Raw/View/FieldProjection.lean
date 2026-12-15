/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Measured.Action.Raw.Fields
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Inputs
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Measured.Action.Raw.View

/-! # The nominal native view exposes the exact raw and paid functions at its mask -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] native_measure_affine_domain raw_fed_measured_window_blocks
  affine_native_result_basis

private def view_operator_at_native_inputs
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
  let spec := original_field_specification data
  let blocks := @raw_fed_measured_window_blocks params capacity inputs.rows inputs.high
    inputs.low total before later outer inputs.bank inputs.ports inputs.scratch S
    inputs.coordinates services environment spec Reference History historyFinite state clear
  blocks.operator entry (point, bits)

private def exact_view_components {R : Register} (view : MeasuredActionRawView R)
    (operator : HilbertOperator R) (weight : ℂ)
    (raw : view.raw = operator) (paid : view.weight = weight) :=
  @PLift.up _ (And.intro raw paid)

-- The two projection equalities reduce the dependent view at the named released basis.
private def raw_view_exact_field_projection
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
    (same : @RawViewReleasedBasisAgreement params capacity total before later scalarWidth outer
      S inputs services Reference data reference released) :=
    let operator := @view_operator_at_native_inputs params capacity total before later scalarWidth
      outer S inputs services environment Reference History historyFinite state clear data entry
      point bits
    let weight := @view_weight_at_native_inputs params capacity total before later scalarWidth
      outer S inputs services environment Reference History historyFinite state clear data entry
      point bits released
    let view := @raw_view_at_native_inputs params capacity total before later scalarWidth outer S
      inputs services environment Reference History historyFinite state clear data reference entry
      point bits certified released same
    @exact_view_components (outer.register.prod (S.prod Reference)) view operator weight rfl rfl

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
