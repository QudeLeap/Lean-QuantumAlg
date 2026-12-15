/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Scheduled.Mask
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.PaidView

/-! # The exact original and retagged operator and Store at the actual mask -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source
open QuantumAlg.EllipticCurve.FullRange

noncomputable section

attribute [local irreducible] retype_raw_fed_aligned_kernel

private def phase_observation_from_protected_reads {Entry Mask : Type}
    {ctx : RuntimeCtx .quantum} {R : Register} {Row Value : Type}
    {read : Row → Store ctx → Value} {original : Entry → Store ctx}
    (reads : ∀ entry (_ : Mask), RetaggedObservationWithReads R read (original entry)) :
    Entry → Mask → RetaggedPhaseObservations ctx R :=
  fun entry mask => (reads entry mask).observation

private abbrev protected_observation_type {Entry Mask Result : Type}
    (_ : Entry → Mask → Result) : Type :=
  Result

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)

section Readout

variable (index : WindowIndex (Nat.add scalarWidth 4))
  {History : Type} [historyFinite : Fintype History]
  (state : RetainedPairedState base capacity scalarWidth empty services Reference History)
  (clear : PairedWindowClearAt base capacity scalarWidth empty params within odd nontrivial
    services Reference state (positionForWindowIndex index))

attribute [local irreducible] chronologicalIndex positionForWindowIndex bankTerminalColumnData

attribute [local irreducible] sparse_indexed_affine_retagged_reads sparse_mask_for_scheduled_claim

private def observe_protected_phase :=
  let reads := @sparse_indexed_affine_retagged_reads base capacity scalarWidth empty params within
    odd nontrivial services environment Reference data index History historyFinite state clear
  @phase_observation_from_protected_reads _ _ _ _ _ _ _ _ reads

private def scheduled_observation_on_readout :
    let observed := @observe_protected_phase base capacity scalarWidth empty params within
      odd nontrivial services environment Reference data index History historyFinite state clear
    RetainedReadoutEntry (chronologicalPreparedContext base capacity scalarWidth empty)
      (Nat.add scalarWidth 4) services History →
    ScheduledPhaseReadoutMask base capacity scalarWidth empty params within odd nontrivial
      services index →
    protected_observation_type observed := by
  dsimp only [ScheduledPhaseReadoutMask, protected_observation_type]
  exact @observe_protected_phase base capacity scalarWidth empty params within
    odd nontrivial services environment Reference data index History historyFinite state clear

end Readout

private def sparse_retagged_phase_observation_at_mask
    (_external : Reference.Index)
    (index : WindowIndex (Nat.add scalarWidth 4))
    {History : Type} [historyFinite : Fintype History]
    (state : RetainedPairedState base capacity scalarWidth empty services Reference History)
    (clear : PairedWindowClearAt base capacity scalarWidth empty params within odd nontrivial
      services Reference state (positionForWindowIndex index)) :=
  let observed := @scheduled_observation_on_readout base capacity scalarWidth empty params within
    odd nontrivial services environment Reference data index History historyFinite state clear
  let decode := @sparse_mask_for_scheduled_claim base capacity scalarWidth empty params within
    odd nontrivial services index
  @scheduled_result_on_measured_mask _ _ _ _ observed decode

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
