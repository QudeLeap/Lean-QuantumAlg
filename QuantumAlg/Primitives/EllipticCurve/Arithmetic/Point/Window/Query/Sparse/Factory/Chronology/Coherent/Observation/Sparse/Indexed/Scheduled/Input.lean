/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Scheduled.Claim.AtMask
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Phase.Consumer

/-! # The scheduled consumer accepts the phase of the same recorded Store and operator -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source
open QuantumAlg.EllipticCurve.FullRange

noncomputable section

attribute [local irreducible] retype_raw_fed_aligned_kernel

private abbrev scheduled_consumer_at_entry_and_mask {Entry Mask Measured : Type}
    {Ready : Entry → Prop}
    (consumer : ∀ entry, Mask → Ready entry → PhaseConsumer)
    (decode : Measured → Mask) :=
  fun entry mask current => consumer entry (decode mask) current

private abbrev ScheduledColumnClaim {Entry Measured : Type}
    {Ready : Entry → Prop}
    (consumer : ∀ entry, Measured → Ready entry → PhaseConsumer)
    (claim : Entry → Measured → Prop) : Prop :=
  ∀ entry mask current, (consumer entry mask current).accepts = claim entry mask

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
    (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
    (within : Nat.le (Arithmetic.Sparse.width params) capacity)
    (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
    (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)
  (external : Reference.Index)
  (index : WindowIndex (Nat.add scalarWidth 4))
  (rest : ScheduledWindowSuffix scalarWidth)
  {History : Type} [historyFinite : Fintype History]
  (state : RetainedPairedState base capacity scalarWidth empty services Reference History)
  (clear : PairedWindowClearAt base capacity scalarWidth empty params within odd nontrivial
    services Reference state (positionForWindowIndex index))

attribute [local irreducible] chronologicalIndex positionForWindowIndex bankTerminalColumnData

private def scheduled_consumer_on_readout :
    ∀ entry : RetainedReadoutEntry (chronologicalPreparedContext base capacity scalarWidth empty)
      (Nat.add scalarWidth 4) services History,
    ScheduledPhaseReadoutMask base capacity scalarWidth empty params within odd nontrivial
      services index →
    @SparseIndexedEntryReady base capacity scalarWidth empty params within odd
      nontrivial data index rest entry.1 → PhaseConsumer := by
  dsimp only [ScheduledPhaseReadoutMask]
  exact @sparse_indexed_phase_consumer base capacity scalarWidth empty params within
    odd nontrivial services environment Reference data external index rest History historyFinite
    state clear

private def sparse_actual_scheduled_consumer :=
  let consumer := @scheduled_consumer_on_readout base capacity scalarWidth empty params within
    odd nontrivial services environment Reference data external index rest History historyFinite
    state clear
  let decoded := @sparse_mask_for_scheduled_claim base capacity scalarWidth empty params within
    odd nontrivial services index
  @scheduled_consumer_at_entry_and_mask _ _ _ _ consumer decoded

private lemma sparse_scheduled_column_claim :
    let actual := @sparse_actual_scheduled_consumer base capacity scalarWidth empty params within
      odd nontrivial services environment Reference data external index rest History historyFinite
      state clear
    let claim := @sparse_literal_scheduled_phase_claim base capacity scalarWidth empty params within
      odd nontrivial services environment Reference data external index History historyFinite
      state clear
    @ScheduledColumnClaim _ _ _ actual claim := by
  dsimp only [sparse_actual_scheduled_consumer, sparse_indexed_phase_consumer,
    scheduled_claim_on_readout, scheduled_consumer_on_readout,
    sparse_literal_scheduled_phase_claim, phase_after_preserved_rows,
    sparse_indexed_phase_geometry, sparse_scheduled_phase_claim_at_mask,
    scheduled_claim_on_recorded_reads]
  intro entry mask current
  apply phase_consumer_claim

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
