/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Paired.Kernel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Kernel.Cast

/-! # The actual retry path kernel at its scheduled code -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Sampling.Recovery Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] Circuit.execute Circuit.pathFintype

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (spec : ModulusSpec capacity) (Reference : Register)
  (index : WindowIndex (Nat.add scalarWidth 4))
  {History : Type} [historyFinite : Fintype History]
  (state : ActualPairedRetryState base capacity scalarWidth empty services Reference History)
  (clear : retryWindowInputDomain base capacity scalarWidth empty params within odd nontrivial
    services Reference index History state)

private def RetryScheduledPathKernel : Type :=
  let ctx := RetryContext base capacity scalarWidth empty
  let reference := PairedExecutionReference scalarWidth Reference
  let mask := RetryMeasuredMask base capacity scalarWidth empty params within odd nontrivial
    services index
  let finite : Fintype mask := retryMeasuredMaskFinite base capacity scalarWidth empty params
    within odd nontrivial services index
  let code := retryPairedWindowCode base capacity scalarWidth empty params within odd nontrivial
    services index
  @PathKernel (Call.Control.model services) ctx reference History historyFinite state code
    mask finite

private def retry_scheduled_path_kernel_at :
    RetryScheduledPathKernel base capacity scalarWidth empty params within odd nontrivial
      services Reference index state :=
  let total := Nat.add scalarWidth 4
  let position := @positionForWindowIndex total index
  let ctx := RetryContext base capacity scalarWidth empty
  let bank := retry_affine_bank base capacity scalarWidth empty params within odd nontrivial
    position
  let ports := retry_affine_ports base capacity scalarWidth empty params within odd nontrivial
    position
  let scratch := retryResetResult base capacity scalarWidth empty
  let coordinates := @chronologicalCutCoordinates total capacity position
  let code := retryPairedWindowCode base capacity scalarWidth empty params within odd nontrivial
    services index
  let same := retry_window_source_code_at base capacity scalarWidth empty params within odd
    nontrivial services environment Reference index
  @retype_raw_fed_path_kernel params capacity _ _ _ total (windowSourceStart position)
    (windowSourceLater position) ctx bank ports scratch (PairedWindowSource total) coordinates
    services environment spec Reference History historyFinite state clear code same

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
