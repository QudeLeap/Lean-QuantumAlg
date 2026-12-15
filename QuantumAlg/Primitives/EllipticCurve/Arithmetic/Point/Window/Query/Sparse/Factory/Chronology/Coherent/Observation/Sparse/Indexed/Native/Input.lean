/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Native.Claim

/-! # The checked native input is the claim of the same measured certificate -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] retype_raw_fed_aligned_kernel

private lemma verified_phase_at_entry {Entry Mask : Type} {R : Register}
    (source : CanonicalPhaseSource Entry Mask R) (entry : Entry) (mask : Mask)
    (admitted : source.columns.ready entry) : phase_claim_from_source source entry mask :=
  (checked_column_from_source source entry mask admitted).down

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

-- Specialize once at an arbitrary physical readout before decoding the measured mask.
private lemma sparse_native_phase_at_readout
    (entry : AffinePointNativeRecord (outer := chronologicalRetainedContext base capacity
      scalarWidth empty) services History)
    (mask : ScheduledPhaseReadoutMask base capacity scalarWidth empty params within odd
      nontrivial services index)
    (current : @SparseIndexedEntryReady base capacity scalarWidth empty params within odd
      nontrivial data index rest entry.1) :
    @sparse_named_native_phase_claim base capacity scalarWidth empty params within
      odd nontrivial services environment Reference data external index History historyFinite
      state clear entry mask :=
  let source := @indexed_affine_phase_source base capacity scalarWidth empty params within odd
    nontrivial services environment Reference data external index History historyFinite state clear
  let position := @positionForWindowIndex (Nat.add scalarWidth 4) index
  @verified_phase_at_entry _ _ _ source entry mask (current.2.2 position)

private lemma sparse_native_phase_proved
    (entry : AffinePointNativeRecord (outer := chronologicalRetainedContext base capacity
      scalarWidth empty) services History)
    (mask : PairedMeasuredOutcome base capacity scalarWidth empty params within odd nontrivial
      services index)
    (current : @SparseIndexedEntryReady base capacity scalarWidth empty params within odd
      nontrivial data index rest entry.1) :
    @sparse_native_phase_claim_at_mask base capacity scalarWidth empty params within
      odd nontrivial services environment Reference data external index History historyFinite
      state clear entry mask :=
  let decode := @sparse_mask_for_scheduled_claim base capacity scalarWidth empty params within
    odd nontrivial services index
  @sparse_native_phase_at_readout base capacity scalarWidth empty params within odd nontrivial
    services environment Reference data external index rest History historyFinite state clear
    entry (decode mask) current

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
