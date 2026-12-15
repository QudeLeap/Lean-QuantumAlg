/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Kernel

/-! # The measured outcome of the actual retry window at a schedule position. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

@[instance_reducible]
private def retry_complete_point_outcome_finite {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum} (services : ClassicalOracleModel)
    (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx) :
    Fintype (CompletePointOutcome physical source (services := services)) :=
  inferInstance

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register)

private abbrev retryMaskColumnAt (index : WindowIndex (scalarWidth + 4)) :=
  let position := positionForWindowIndex index
  let bank := retry_affine_bank base capacity scalarWidth empty params within odd nontrivial
    position
  bankTerminalColumnData bank

private abbrev RetryArithmeticMask (index : WindowIndex (scalarWidth + 4)) :=
  let column := retryMaskColumnAt base capacity scalarWidth empty params within odd nontrivial index
  CompletePointOutcome column.physical column.source (services := services)

@[instance_reducible]
private def retry_arithmetic_mask_finite (index : WindowIndex (scalarWidth + 4)) :=
  let column := retryMaskColumnAt base capacity scalarWidth empty params within odd nontrivial index
  retry_complete_point_outcome_finite services column.physical column.source

private abbrev RetryMeasuredMask (index : WindowIndex (scalarWidth + 4)) :=
  RetryArithmeticMask base capacity scalarWidth empty params within odd nontrivial services index ×
    Bits (windowSourceWidth capacity (positionForWindowIndex index))

@[instance_reducible]
private def retryMeasuredMaskFinite (index : WindowIndex (scalarWidth + 4)) :=
  let width := windowSourceWidth capacity (positionForWindowIndex index)
  let finite := retry_arithmetic_mask_finite base capacity scalarWidth empty params within odd
    nontrivial services index
  @instFintypeProd _ (Bits width) finite inferInstance

private def certified_retry_measured_step (spec : ModulusSpec capacity)
    (index : WindowIndex (scalarWidth + 4)) (History : Type) [Fintype History]
    (state : ActualPairedRetryState base capacity scalarWidth empty services Reference History)
    (ready : retryWindowInputDomain base capacity scalarWidth empty params within odd nontrivial
      services Reference index History state) :
    let mask := RetryMeasuredMask base capacity scalarWidth empty params within odd nontrivial
      services index
    letI := retryMeasuredMaskFinite base capacity scalarWidth empty params within odd
      nontrivial services index
    let output := retryFedWindow base capacity scalarWidth empty params within odd nontrivial
      services environment Reference index History state
    AlignedMeasuredColumn (Outcome := mask) state output :=
  retry_aligned_window_at base capacity scalarWidth empty params within odd nontrivial services
    environment Reference spec index state ready

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
