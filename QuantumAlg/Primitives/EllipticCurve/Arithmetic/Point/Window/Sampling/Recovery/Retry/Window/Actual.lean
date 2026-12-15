/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Cut
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Head
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Head.Interface
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Aligned
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Prefix
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Index

/-! # The coherent window uses the actual schoolbook retry bank and inverse code -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence
open ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (position : Fin (completedWindowCount (scalarWidth + 4)))
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register)

private def retry_affine_bank :=
  let index := @chronologicalIndex (scalarWidth + 4) position
  retryWindowData base capacity scalarWidth empty params within odd nontrivial index

private def retry_affine_ports :=
  let index := @chronologicalIndex (scalarWidth + 4) position
  retryWindowPorts base capacity scalarWidth empty params within odd nontrivial index

private def retry_affine_source_head :=
  let bank := retry_affine_bank base capacity scalarWidth empty params within odd
    nontrivial position
  let ports := retry_affine_ports base capacity scalarWidth empty params within odd
    nontrivial position
  let scratch := retryResetResult base capacity scalarWidth empty
  let coordinates := @chronologicalCutCoordinates (scalarWidth + 4) capacity position
  rawFedSourceHead bank ports scratch coordinates services environment Reference

private lemma retry_affine_source_head_code :
    let index := @chronologicalIndex (scalarWidth + 4) position
    (retry_affine_source_head base capacity scalarWidth empty params within odd nontrivial
      position services environment Reference).code =
      retryWindow base capacity scalarWidth empty params within odd nontrivial services index :=
  rfl

private abbrev ActualPairedRetryState (History : Type) [Fintype History] :=
  State (RetryContext base capacity scalarWidth empty)
    (PairedExecutionReference scalarWidth Reference) (services.HiddenState × History)

private abbrev RetryPairedWindowClear {History : Type} [Fintype History]
    (state : ActualPairedRetryState base capacity scalarWidth empty services Reference History) :=
  let ports := retry_affine_ports base capacity scalarWidth empty params within odd
    nontrivial position
  ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state

private def paired_retry_window_at {History : Type} [Fintype History]
    (state : ActualPairedRetryState base capacity scalarWidth empty services Reference History)
    (spec : ModulusSpec capacity)
    (clear : RetryPairedWindowClear base capacity scalarWidth empty params within odd nontrivial
      position services Reference state) :=
  let bank := retry_affine_bank base capacity scalarWidth empty params within odd
    nontrivial position
  let ports := retry_affine_ports base capacity scalarWidth empty params within odd
    nontrivial position
  let scratch := retryResetResult base capacity scalarWidth empty
  let coordinates := @chronologicalCutCoordinates (scalarWidth + 4) capacity position
  certified_raw_fed_window bank ports scratch coordinates services environment spec Reference
    state clear

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
