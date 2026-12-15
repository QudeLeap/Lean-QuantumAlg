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

/-! # The original affine start and cleared target of the same native action -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def measured_native_basis_of_geometry
    {ctx : RuntimeCtx .quantum} {total active : Nat}
    {ports : Ports ctx total active} {Reference : Register}
    (geometry : AffinePhaseGeometry ports Reference) : (ctx.register.prod Reference).Index :=
  geometry.released.native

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

private abbrev retry_native_field_action_at_cut :
    RetryNativePointAtCut base capacity scalarWidth empty params within odd
      nontrivial services data.position →
    RetryNativeCertifiedReadoutAtCut capacity scalarWidth data.position →
    @RetryNativeActionDomain base capacity scalarWidth empty params within odd
      nontrivial services environment Reference data History historyFinite state clear
      external entry →
    MeasuredActionProof (RetryNativeMeasuredRegister base capacity scalarWidth empty Reference) :=
  @retry_native_measured_action_at_cut base capacity scalarWidth empty params within odd
    nontrivial services environment Reference data History historyFinite state clear external entry

private def retry_native_field_geometry_at_cut :
    AffinePhaseGeometry
      (retry_affine_ports base capacity scalarWidth empty params within odd nontrivial
        data.position)
      (PairedExecutionReference scalarWidth Reference) :=
  actual_retry_affine_geometry base capacity scalarWidth empty params within odd
    nontrivial data services Reference external

variable
  (point : RetryNativePointAtCut base capacity scalarWidth empty params within odd
    nontrivial services data.position)
  (readout : RetryNativeCertifiedReadoutAtCut capacity scalarWidth data.position)
  (admitted : @RetryNativeActionDomain base capacity scalarWidth empty params within odd
    nontrivial services environment Reference data History historyFinite state clear external entry)

private lemma retry_native_action_start_matches_geometry :
    let actual : MeasuredActionProof
        (RetryNativeMeasuredRegister base capacity scalarWidth empty Reference) :=
      @retry_native_field_action_at_cut base capacity scalarWidth empty params within odd
        nontrivial services environment Reference data History historyFinite state clear external
        entry point readout admitted
    let geometry := @retry_native_field_geometry_at_cut base capacity scalarWidth empty params
      within odd nontrivial services Reference data external
    actual.start = geometry.initial := by
  dsimp only [retry_native_field_action_at_cut, retry_native_field_geometry_at_cut,
    retry_native_measured_action_at_cut, measured_action_at_affine_cut,
    verified_affine_native_columns, measured_action_proof, actual_retry_affine_geometry,
    affine_geometry_for_window_ports, affine_input_basis, native_affine_word_labels,
    retry_native_cut_ports]

private def retry_native_outer_basis_at_cut :
    (RetryNativeMeasuredRegister base capacity scalarWidth empty Reference).Index :=
  let geometry := @retry_native_field_geometry_at_cut base capacity scalarWidth empty params
    within odd nontrivial services Reference data external
  measured_native_basis_of_geometry geometry

private abbrev native_projection_matches {Carrier Value : Type} (read : Carrier → Value)
    (input : Carrier) (expected : Value) : Prop :=
  read input = expected

private lemma native_projection_matches_self {Carrier Value : Type} (read : Carrier → Value)
    (input : Carrier) : native_projection_matches read input (read input) :=
  Eq.refl (read input)

attribute [local irreducible] QuantumLayout.register

private def MeasuredNativeBasisMatches {ctx : RuntimeCtx .quantum} {total active : Nat}
    {ports : Ports ctx total active} {Reference : Register}
    (geometry : AffinePhaseGeometry ports Reference)
    (basis : (ctx.register.prod Reference).Index) : Prop :=
  let read := @measured_native_basis_of_geometry ctx total active ports Reference
  native_projection_matches read geometry basis

private lemma measured_native_basis_matches_geometry
    {ctx : RuntimeCtx .quantum} {total active : Nat}
    {ports : Ports ctx total active} {Reference : Register}
    (geometry : AffinePhaseGeometry ports Reference) :
    MeasuredNativeBasisMatches geometry (measured_native_basis_of_geometry geometry) :=
  let read := @measured_native_basis_of_geometry ctx total active ports Reference
  native_projection_matches_self read geometry

private lemma retry_native_geometry_released_basis_at_cut :
    let geometry := @retry_native_field_geometry_at_cut base capacity scalarWidth empty params
      within odd nontrivial services Reference data external
    MeasuredNativeBasisMatches geometry
      (@retry_native_outer_basis_at_cut base capacity scalarWidth empty params within odd
        nontrivial services Reference data external) :=
  let geometry := @retry_native_field_geometry_at_cut base capacity scalarWidth empty params
    within odd nontrivial services Reference data external
  measured_native_basis_matches_geometry geometry

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
