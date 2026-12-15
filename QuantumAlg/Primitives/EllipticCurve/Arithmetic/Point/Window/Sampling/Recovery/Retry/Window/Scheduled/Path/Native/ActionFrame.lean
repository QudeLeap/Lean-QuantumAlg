/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Cut
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Head
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Seed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.At
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.MeasuredColumnNormal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Native.Measured
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.RawNative
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Prefix
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Index
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Actual
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.ActiveWidth
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Cut
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Index.Data
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Source.Advance

/-! # The register, readout and admission of the original paid native retry entry -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private abbrev RetryNativeMeasuredRegister (base : RuntimeCtx .quantum)
    (capacity scalarWidth : Nat) (empty : base.quantumWires = []) (Reference : Register) :
    Register :=
  (RetryContext base capacity scalarWidth empty).register.prod
    (PairedExecutionReference scalarWidth Reference)

private abbrev RetryNativeReadoutAtCut (capacity scalarWidth : Nat)
    (position : ChronologicalPosition scalarWidth) :=
  Bits (@Sampling.windowSourceWidth (Nat.add scalarWidth 4) capacity position)

private def retry_native_seed_readout (capacity scalarWidth : Nat)
    (position : ChronologicalPosition scalarWidth)
    (readout : Bits (@Sampling.windowSourceWidth (Nat.add scalarWidth 4) capacity position)) :
    let cutoff := chronologicalIndex (Nat.add scalarWidth 4) position
    Bits (seedActiveWidth (cutoff.queryHighRemaining capacity) (cutoff.queryLowWidth capacity)) :=
  Eq.mp (congrArg Bits (retry_native_cut_active_width capacity scalarWidth position)) readout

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

private abbrev RetryNativePointAtCut (position : ChronologicalPosition scalarWidth) :=
  let bank := retry_affine_bank base capacity scalarWidth empty params within odd nontrivial
    position
  AffinePointNativeOutcome bank services

private def RetryNativeActionDomain : Prop :=
  let position := data.position
  let before := retry_native_before_cut scalarWidth position
  let later := retry_native_after_cut scalarWidth position
  let source := PairedWindowSource (Nat.add scalarWidth 4)
  let bank := retry_affine_bank base capacity scalarWidth empty params within odd nontrivial
    position
  let ports := retry_native_cut_ports base capacity scalarWidth empty params within odd
    nontrivial position
  let coordinates := retry_native_cut_coordinates capacity scalarWidth position
  let scratch := retryResetResult base capacity scalarWidth empty
  let reference := original_affine_cut_reference data Reference external
  native_measure_affine_domain (before := before) (later := later) bank ports scratch
    (S := source) coordinates services environment Reference (historyFinite := historyFinite)
    state clear data reference entry


end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
