/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Paid.Readback.Entry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Retry.Protected.ReadFrame

/-! # The original indexed entry preserves protected paid reads for each original mask -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Sampling.Recovery Query.Sparse.Sequence ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source QuantumAlg.EllipticCurve.FullRange

noncomputable section

attribute [local irreducible] Circuit.execute Circuit.pathFintype
  ScheduledPathProtectedReads raw_fed_path_paid_store_readback

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)

/-- Bind the raw read law to the actual bank before selecting a service record. -/
private abbrev retry_paid_reads_provider_at_position
    (position : Fin (completedWindowCount (Nat.add scalarWidth 4))) :=
  let total : Nat := Nat.add scalarWidth 4
  let ctx := RetryContext base capacity scalarWidth empty
  let bank := @retry_affine_bank base capacity scalarWidth empty params within odd
    nontrivial position
  let ports := @retry_affine_ports base capacity scalarWidth empty params within odd
    nontrivial position
  let scratch := @retryResetResult base capacity scalarWidth empty
  let coordinates := @chronologicalCutCoordinates total capacity position
  @raw_fed_path_paid_reads_for_entry params capacity _ _ _ total
    (windowSourceStart position) (windowSourceLater position) ctx bank ports scratch
    (PairedWindowSource total) coordinates

variable
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (spec : ModulusSpec capacity) (Reference : Register)
  (index : WindowIndex (Nat.add scalarWidth 4))
  {History : Type} [historyFinite : Fintype History]
  (state : ActualPairedRetryState base capacity scalarWidth empty services Reference History)
  (clear : retryWindowInputDomain base capacity scalarWidth empty params within odd nontrivial
    services Reference index History state)

private lemma retry_scheduled_paid_reads_for_entry
    (entry : RetryProtectedReadEntry base capacity scalarWidth empty services History) :
    ∀ mask : RetryProtectedReadMask base capacity scalarWidth empty params within odd nontrivial
        services index,
      @RetryProtectedReadLaw base capacity scalarWidth empty params within odd nontrivial
        services environment spec Reference index History historyFinite state clear entry mask := by
  let total := Nat.add scalarWidth 4
  let position := retry_protected_read_position scalarWidth index
  let cut := @chronologicalIndex total position
  let code := retryPairedWindowCode base capacity scalarWidth empty params within odd
    nontrivial services index
  let same := retry_window_source_code_at base capacity scalarWidth empty params within odd
    nontrivial services environment Reference index
  let keys := retry_scheduled_result_keys base capacity scalarWidth empty params within odd
    nontrivial cut
  let read := @retry_paid_reads_provider_at_position base capacity scalarWidth empty params
    within odd nontrivial position
  let reads := @read services environment spec Reference History historyFinite state clear
    code same entry keys
  intro mask
  unfold RetryProtectedReadLaw retry_scheduled_paid_store_readback_at
  exact reads mask

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
