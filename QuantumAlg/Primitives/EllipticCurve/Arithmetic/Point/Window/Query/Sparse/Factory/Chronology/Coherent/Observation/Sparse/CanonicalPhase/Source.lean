/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Phase.Packet
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Step.Phase

/-! # The native frame and its verified phase travel in one source record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private structure CanonicalPhaseSource (Entry Mask : Type) (R : Register) where
  columns : CanonicalMeasuredPhaseColumns Entry Mask R
  verified : columns.Verified

private def phase_source_carrier {Entry Mask : Type} {R : Register}
    (_ : CanonicalMeasuredPhaseColumns Entry Mask R) : Type :=
  CanonicalPhaseSource Entry Mask R

private def checked_column_from_source {Entry Mask : Type} {R : Register}
    (source : CanonicalPhaseSource Entry Mask R) :=
  @canonical_measured_column_at Entry Mask R source.columns source.verified

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)
  {History : Type} [historyFinite : Fintype History]
  (state : RetainedPairedState base capacity scalarWidth empty services Reference History)
  (clear : PairedWindowClearAt base capacity scalarWidth empty params within odd nontrivial
    services Reference state data.position)

-- The packet and the plain column law use the very same frame, readiness and basis.
private lemma sparse_canonical_phase_columns_verified (external : Reference.Index) :
    (@sparse_canonical_phase_columns base capacity scalarWidth empty params within odd
      nontrivial services environment Reference data History historyFinite state clear
      external).Verified :=
  @sparse_window_phase_at_canonical_basis base capacity scalarWidth empty params within odd
    nontrivial services environment Reference data History historyFinite state clear external

private def sparse_canonical_phase_source (external : Reference.Index) :
    phase_source_carrier
      (@sparse_canonical_phase_columns base capacity scalarWidth empty params within odd
        nontrivial services environment Reference data History historyFinite state clear
        external) := by
  let columns := @sparse_canonical_phase_columns base capacity scalarWidth empty params within odd
    nontrivial services environment Reference data History historyFinite state clear external
  have verified : columns.Verified := by
    dsimp only [columns]
    exact @sparse_canonical_phase_columns_verified base capacity scalarWidth empty params within odd
      nontrivial services environment Reference data History historyFinite state clear external
  exact CanonicalPhaseSource.mk columns verified

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
