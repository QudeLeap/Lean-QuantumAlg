/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Phase.Map
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Scheduled.Mask

/-! # The actual native phase claim in terms of its measured certificate -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] retype_raw_fed_aligned_kernel

private def canonical_measured_phase_claim {Entry Mask : Type} {R : Register}
    (columns : CanonicalMeasuredPhaseColumns Entry Mask R) (entry : Entry) (mask : Mask) : Prop :=
  let measured := columns.frame.certificate entry mask
  ColumnPhaseLaw measured.operator columns.start columns.stop measured.arithmetic
    measured.incoming measured.outgoing

private def phase_claim_from_source {Entry Mask : Type} {R : Register}
    (source : CanonicalPhaseSource Entry Mask R) : Entry → Mask → Prop :=
  canonical_measured_phase_claim source.columns

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
    (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
    (within : Nat.le (Arithmetic.Sparse.width params) capacity)
    (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
    (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)
  (external : Reference.Index)
  (index : WindowIndex (Nat.add scalarWidth 4))
  {History : Type} [historyFinite : Fintype History]
  (state : RetainedPairedState base capacity scalarWidth empty services Reference History)
  (clear : PairedWindowClearAt base capacity scalarWidth empty params within odd nontrivial
    services Reference state (positionForWindowIndex index))

attribute [local irreducible] chronologicalIndex positionForWindowIndex bankTerminalColumnData

private def sparse_raw_native_phase_claim
    (entry : AffinePointNativeRecord (outer := chronologicalRetainedContext base capacity
      scalarWidth empty) services History) :=
  let source := @indexed_affine_phase_source base capacity scalarWidth empty params within odd
    nontrivial services environment Reference data external index History historyFinite state clear
  let claim := @phase_claim_from_source _ _ _ source
  claim entry

-- Name the physical readout before applying the same decoder as the scheduled claim.
private def sparse_named_native_phase_claim
    (entry : AffinePointNativeRecord (outer := chronologicalRetainedContext base capacity
      scalarWidth empty) services History) :
    ScheduledPhaseReadoutMask base capacity scalarWidth empty params within odd nontrivial
      services index → Prop := by
  dsimp only [ScheduledPhaseReadoutMask, SparsePhaseOutcome]
  exact @sparse_raw_native_phase_claim base capacity scalarWidth empty params within odd
    nontrivial services environment Reference data external index History historyFinite
    state clear entry

attribute [local irreducible] sparse_named_native_phase_claim sparse_mask_for_scheduled_claim

private def sparse_native_phase_claim_at_mask :=
  let claim := @sparse_named_native_phase_claim base capacity scalarWidth empty params within
    odd nontrivial services environment Reference data external index History historyFinite
    state clear
  let decode := @sparse_mask_for_scheduled_claim base capacity scalarWidth empty params within
    odd nontrivial services index
  @scheduled_result_on_measured_mask _ _ _ _ claim decode

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
