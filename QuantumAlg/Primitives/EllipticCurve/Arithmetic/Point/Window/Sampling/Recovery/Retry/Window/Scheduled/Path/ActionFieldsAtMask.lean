/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Raw.View.FieldProjection

/-! # The actual native action fields at the same measured pair -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] native_measure_affine_domain raw_fed_measured_window_blocks
  affine_native_result_basis

private def native_fields_after_mask_equality
    {R : Register} {Point Readout : Type}
    (raw : Point → Readout → HilbertOperator R) (weight : Point → Readout → R.Index → ℂ)
    (released : R.Index) (view : MeasuredActionRawView R)
    (point : Point) (bits : Readout)
    (seen : PLift (view.raw = raw point bits ∧ view.weight = weight point bits released))
    (original : Point × Readout) (same : (point, bits) = original) :
    PLift (view.action.operator = raw original.1 original.2 ∧
      view.action.coefficient = weight original.1 original.2 released) := by
  subst original
  exact @PLift.up _ ⟨view.rawMatches.trans seen.down.1, view.weightMatches.trans seen.down.2⟩

private def raw_action_fields_at_same_mask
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
    (same : RawViewReleasedBasisAgreement inputs services Reference data reference released) :=
  let raw := @view_operator_at_native_inputs params capacity total before later scalarWidth
    outer S inputs services environment Reference History historyFinite state clear data entry
  let weight := @view_weight_at_native_inputs params capacity total before later scalarWidth
    outer S inputs services environment Reference History historyFinite state clear data entry
  let seen := @raw_view_exact_field_projection params capacity total before later scalarWidth
    outer S inputs services environment Reference History historyFinite state clear data reference
    entry point bits certified released same
  let view := @raw_view_at_native_inputs params capacity total before later scalarWidth outer S
    inputs services environment Reference History historyFinite state clear data reference entry
    point bits certified released same
  native_fields_after_mask_equality raw weight released view point bits seen

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
