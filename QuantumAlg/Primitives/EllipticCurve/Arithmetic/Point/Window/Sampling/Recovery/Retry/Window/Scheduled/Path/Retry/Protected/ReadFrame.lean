/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Paid.Store.Readback
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Raw.Phase
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Cut
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Index
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Prefix
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Source.Advance
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Paid.ResultRead
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.WorkResultKeys
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.ReadKeys

/-! # The indexed entry and paid Store used by protected reads. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace AllocationSource Sampling Query.Sparse.Sequence
open ClassicalRoutines.EllipticCurve.WindowTables ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private lemma scheduled_read_keys_of_separation {Cell : Type}
    {ScratchFree WorkFree ScopeFree : Cell → Prop}
    (scratch : ∀ cell, ScratchFree cell) (work : ∀ cell, WorkFree cell)
    (scopes : ∀ cell, PLift (ScopeFree cell)) :
    ∀ cell, ScratchFree cell ∧ WorkFree cell ∧ ScopeFree cell :=
  fun cell => ⟨scratch cell, work cell, (scopes cell).down⟩

private def retry_protected_read_position (scalarWidth : Nat)
    (index : WindowIndex (Nat.add scalarWidth 4)) : ChronologicalPosition scalarWidth :=
  @positionForWindowIndex (Nat.add scalarWidth 4) index

private def retry_protected_read_before (scalarWidth : Nat)
    (position : ChronologicalPosition scalarWidth) : Nat :=
  @Sampling.windowSourceStart (Nat.add scalarWidth 4) position

private def retry_protected_read_after (scalarWidth : Nat)
    (position : ChronologicalPosition scalarWidth) : Nat :=
  @Sampling.windowSourceLater (Nat.add scalarWidth 4) position

private def retry_protected_read_coordinates (capacity scalarWidth : Nat)
    (position : ChronologicalPosition scalarWidth) :
    let total := Nat.add scalarWidth 4
    let before := retry_protected_read_before scalarWidth position
    let active := @Sampling.windowSourceWidth total capacity position
    let later := retry_protected_read_after scalarWidth position
    (PairedWindowSource total).Index ≃ (Qubits (before + (active + later))).Index :=
  @chronologicalCutCoordinates (Nat.add scalarWidth 4) capacity position

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)

private def RetryScheduledResultKeys (index : WindowIndex (scalarWidth + 4)) : Prop :=
  let bank := retryWindowData base capacity scalarWidth empty params within odd nontrivial index
  let ports := retryWindowPorts base capacity scalarWidth empty params within odd nontrivial index
  let scratch := retryResetResult base capacity scalarWidth empty
  ScheduledPathResultReadKeys bank ports scratch

private lemma retry_scheduled_result_keys (index : WindowIndex (scalarWidth + 4)) :
    RetryScheduledResultKeys base capacity scalarWidth empty params within odd nontrivial index :=
  let scratch := @retry_scratch_does_not_write_result base capacity scalarWidth empty
  let work := @retry_work_does_not_write_result base capacity scalarWidth empty params within odd
    nontrivial index
  let scopes := @retry_scoped_result_read_free base capacity scalarWidth empty params within odd
    nontrivial index
  let keys := @scheduled_read_keys_of_separation _ _ _ _ scratch work scopes
  keys

private abbrev RetryProtectedReadEntry (services : ClassicalOracleModel) (History : Type) :=
  ScheduledPathPaidReadEntry (RetryContext base capacity scalarWidth empty) services History

private abbrev RetryProtectedReadMask (services : ClassicalOracleModel)
    (index : WindowIndex (Nat.add scalarWidth 4)) :=
  RetryMeasuredMask base capacity scalarWidth empty params within odd nontrivial services index

variable (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (spec : ModulusSpec capacity) (Reference : Register)
  (index : WindowIndex (Nat.add scalarWidth 4))
  {History : Type} [historyFinite : Fintype History]
  (state : ActualPairedRetryState base capacity scalarWidth empty services Reference History)
  (clear : retryWindowInputDomain base capacity scalarWidth empty params within odd nontrivial
    services Reference index History state)

private def RetryProtectedReadLaw
    (entry : RetryProtectedReadEntry base capacity scalarWidth empty services History)
    (mask : RetryProtectedReadMask base capacity scalarWidth empty params within odd nontrivial
      services index) : Prop :=
  let position := retry_protected_read_position scalarWidth index
  let ports := retry_affine_ports base capacity scalarWidth empty params within odd nontrivial
    position
  let readback := @retry_scheduled_paid_store_readback_at base capacity scalarWidth empty params
    within odd nontrivial services environment spec Reference index History historyFinite
    state clear
  ScheduledPathProtectedReads ports entry.1 (readback.paid entry mask)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
