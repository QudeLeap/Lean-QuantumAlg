/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.ActionFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Measured.Core

/-! # The measured affine-column proof at the original paid retry cut -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] native_measure_affine_domain

private abbrev RetryNativeCertifiedReadoutAtCut (capacity scalarWidth : Nat)
    (position : ChronologicalPosition scalarWidth) :=
  let cutoff := @chronologicalIndex (Nat.add scalarWidth 4) position
  Bits (seedActiveWidth (cutoff.queryHighRemaining capacity) (cutoff.queryLowWidth capacity))

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)
  {History : Type} [historyFinite : Fintype History]
  (state : ActualPairedRetryState base capacity scalarWidth empty services Reference History)
  (clear : RetryPairedWindowClear base capacity scalarWidth empty params within odd nontrivial
    data.position services Reference state)
  (external : Reference.Index)
  (entry : AffinePointNativeRecord (outer := RetryContext base capacity scalarWidth empty)
    services History)

private def retry_native_measured_action_at_cut :
    RetryNativePointAtCut base capacity scalarWidth empty params within odd
      nontrivial services data.position →
    RetryNativeCertifiedReadoutAtCut capacity scalarWidth data.position →
    @RetryNativeActionDomain base capacity scalarWidth empty params within odd
      nontrivial services environment Reference data History historyFinite state clear
      external entry →
    MeasuredActionProof (RetryNativeMeasuredRegister base capacity scalarWidth empty Reference) :=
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
  @measured_action_at_affine_cut params capacity _ high low total before later scalarWidth
    outer bank ports scratch source coordinates services environment Reference History historyFinite
    state clear data reference entry

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
