/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Actual
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.CertProjections
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Run

/-! # The actual retry window follows its exact recorded kernel at any schedule position -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register)

private abbrev retryPairedWindowCode :=
  retryWindow base capacity scalarWidth empty params within odd nontrivial services

private lemma retry_window_source_code_at (index : WindowIndex (scalarWidth + 4)) :
    (retry_affine_source_head base capacity scalarWidth empty params within odd nontrivial
      (positionForWindowIndex index) services environment Reference).code =
      retryPairedWindowCode base capacity scalarWidth empty params within odd nontrivial
        services index := by
  let position := positionForWindowIndex index
  let source := retry_affine_source_head_code base capacity scalarWidth empty params within odd
    nontrivial position services environment Reference
  let code := retryPairedWindowCode base capacity scalarWidth empty params within odd
    nontrivial services
  exact source.trans (congrArg code (chronologicalIndex_positionForWindowIndex index))

private abbrev RetryPairedOutput (History : Type) [Fintype History]
    (code : Circuit (Call.Control.model services) (RetryContext base capacity scalarWidth empty)
      (RetryContext base capacity scalarWidth empty) true) :=
  ActualPairedRetryState base capacity scalarWidth empty services Reference (History × code.Path)

private def retryFedWindow :
    WindowStepState (retryPairedWindowCode base capacity scalarWidth empty params within odd
      nontrivial services) (PairedExecutionReference scalarWidth Reference) := by
  intro index History _ state
  let position := positionForWindowIndex index
  let source := retry_affine_source_head base capacity scalarWidth empty params within odd
    nontrivial position services environment Reference
  let same := retry_window_source_code_at base capacity scalarWidth empty params within odd
    nontrivial services environment Reference index
  exact cast (congrArg (RetryPairedOutput base capacity scalarWidth empty services Reference
    History) same) (source.fed History state)

private def retryWindowInputDomain :
    WindowInputDomain (scalarWidth + 4) (RetryContext base capacity scalarWidth empty) services
      (PairedExecutionReference scalarWidth Reference) :=
  fun index _ _ state => RetryPairedWindowClear base capacity scalarWidth empty params within odd
    nontrivial (positionForWindowIndex index) services Reference state

private def retry_aligned_window_at (spec : ModulusSpec capacity)
    (index : WindowIndex (scalarWidth + 4)) {History : Type} [Fintype History]
    (state : ActualPairedRetryState base capacity scalarWidth empty services Reference History)
    (clear : retryWindowInputDomain base capacity scalarWidth empty params within odd nontrivial
      services Reference index History state) :=
  let total := Nat.add scalarWidth 4
  let position := positionForWindowIndex index
  let bank := retry_affine_bank base capacity scalarWidth empty params within odd
    nontrivial position
  let ports := retry_affine_ports base capacity scalarWidth empty params within odd
    nontrivial position
  let scratch := retryResetResult base capacity scalarWidth empty
  let digits := @chronologicalCutCoordinates total capacity position
  let same := retry_window_source_code_at base capacity scalarWidth empty params within odd
    nontrivial services environment Reference index
  retype_raw_fed_aligned_kernel bank ports scratch digits services environment spec Reference
    state clear same

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
