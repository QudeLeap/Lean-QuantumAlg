/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Kernel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Kernel.Cast

/-! # The returned Store on each outcome of the actual scheduled retry kernel -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Sampling.Recovery Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] Circuit.execute Circuit.pathFintype

/-- Record the paid Store and its actual retained Fourier write at each measured outcome. -/
private structure ScheduledPaidStoreReadback {Entry Outcome : Type} {ctx : RuntimeCtx .quantum}
    (scheduled : Entry → Outcome → Store ctx) where
  paid : Entry → Outcome → Store ctx
  returned : Entry → Outcome → Store ctx
  writeOutcome : Store ctx → Outcome → Store ctx
  agrees (entry : Entry) (outcome : Outcome) : scheduled entry outcome = returned entry outcome
  emitted (entry : Entry) (outcome : Outcome) :
    returned entry outcome = writeOutcome (paid entry outcome) outcome

/-- The scheduled record has the Store written by the actual inverse readout. -/
private lemma ScheduledPaidStoreReadback.scheduled_emitted {Entry Outcome : Type}
    {ctx : RuntimeCtx .quantum} {scheduled : Entry → Outcome → Store ctx}
    (readback : ScheduledPaidStoreReadback scheduled) (entry : Entry) (outcome : Outcome) :
    scheduled entry outcome = readback.writeOutcome (readback.paid entry outcome) outcome :=
  (readback.agrees entry outcome).trans (readback.emitted entry outcome)

private def path_kernel_returned_store {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {Reference : Register} {History Outcome : Type} [historyFinite : Fintype History]
    [outcomeFinite : Fintype Outcome] {state : State ctx Reference (model.HiddenState × History)}
    {code : Circuit model ctx ctx true} (kernel : PathKernel state code Outcome) :
    (Store ctx × (model.HiddenState × History)) → Outcome → Store ctx :=
  fun entry outcome => (kernel.measure.kernel.record entry outcome).1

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

private def retryScheduledProjectedStoreAtIndex :=
  let ctx := RetryContext base capacity scalarWidth empty
  let reference := PairedExecutionReference scalarWidth Reference
  let mask := RetryMeasuredMask base capacity scalarWidth empty params within odd nontrivial
    services index
  let finite : Fintype mask := retryMeasuredMaskFinite base capacity scalarWidth empty params
    within odd nontrivial services index
  let code := retryPairedWindowCode base capacity scalarWidth empty params within odd nontrivial
    services index
  let packed := @retry_scheduled_path_kernel_at base capacity scalarWidth empty params within odd
    nontrivial services environment spec Reference index History historyFinite state clear
  @path_kernel_returned_store (Call.Control.model services) ctx reference History mask historyFinite
    finite state code packed

private def retry_scheduled_path_store_at :=
  @retryScheduledProjectedStoreAtIndex base capacity scalarWidth empty params within odd
    nontrivial services environment spec Reference index History historyFinite state clear

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
