/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Phase.At.CertifiedMask
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Geometry.RawFields

/-! # The certified native view starts and ends at the declared affine bases -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] native_measure_affine_domain raw_fed_measured_window_blocks
  affine_native_result_basis

-- The measured action fields and protected reads share the mask from the certified view.
variable
    {params : Arithmetic.Sparse.Parameters} {capacity total before later scalarWidth : Nat}
    {outer : RuntimeCtx .quantum} {S : Register}
    (inputs : RetryNativeColumnInputs params capacity total before later outer S)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (state : State outer (S.prod Reference) (Prod services.HiddenState History))
    (clear : ∀ bit, QuditShift.WireSupported (inputs.ports.wires bit) 0 state)
    (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (reference : (S.prod Reference).Index)
    (code : Circuit (Call.Control.model services) outer outer true)
    (codeSame : (@selected_head params capacity total before later outer S inputs services
      environment Reference).code = code)
    (position : Fin (completedWindowCount total))
    (cuts : ScheduledPhasePorts capacity position inputs.ports)
    (entry : AffinePointNativeRecord (outer := outer) services History)
    (point : AffinePointNativeOutcome inputs.bank services)
    (bits : Bits (seedActiveWidth inputs.high inputs.low))
    (certified : @current_native_domain params capacity total before later scalarWidth outer S
      inputs services environment Reference History historyFinite state clear data reference
      entry)
    (geometry : @AffinePhaseGeometry outer total (seedActiveWidth inputs.high inputs.low)
      inputs.ports (S.prod Reference))
    (released : @RawViewReleasedBasisAgreement params capacity total before later scalarWidth
      outer S inputs services Reference data reference
      (@measured_native_basis_of_geometry outer total (seedActiveWidth inputs.high inputs.low)
        inputs.ports (S.prod Reference) geometry))

private def checked_phase_view :=
  let R := outer.register.prod (S.prod Reference)
  let clearInput := @raw_view_input_clear_for_indexed_inputs params capacity total before later
    outer S inputs Reference
  let basis := @measured_native_basis_of_geometry outer total
    (seedActiveWidth inputs.high inputs.low) inputs.ports (S.prod Reference) geometry
  let finish := @checked_stop_after_clear R clearInput clearInput basis rfl
  @raw_view_after_released_basis_checked_stop params capacity total before later scalarWidth
    outer S inputs services environment Reference History historyFinite state clear data
    reference entry basis released finish point bits certified

private def checked_phase_law
    (starts : affine_input_basis inputs.bank (S.prod Reference) data reference =
      geometry.initial) :=
  let ends := @checked_phase_view params capacity total before later scalarWidth outer S
    inputs services environment Reference History historyFinite state clear data reference
    entry point bits certified geometry released
  let stop := @RawViewCheckedStop.stopped _ ends
  let phase := @raw_phase_at_certified_native_mask params capacity total before later scalarWidth
    outer S inputs services environment Reference History historyFinite state clear data
    reference code codeSame position cuts entry point bits certified geometry released
  let orig := Prod.mk point bits
  let same := @Eq.refl _ orig
  fun amplitude => phase orig same amplitude starts stop

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
