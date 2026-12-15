/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.CanonicalPhase.Shape
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.CanonicalRecordPhase
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Step.Basis
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Scheduled.Phase.Domain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase.At
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase.Geometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.EgressAt

/-! # The actual affine phase column names its canonical incoming and outgoing basis -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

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

private lemma sparse_window_phase_at_canonical_basis (external : Reference.Index) :
    SparseCanonicalPhaseAt base capacity scalarWidth empty params within odd nontrivial
      services environment Reference data state clear external := by
  unfold SparseCanonicalPhaseAt
  apply record_phase_on_canonical_basis
  · exact @original_affine_phase_on_loaded_row base capacity scalarWidth empty params within
      odd nontrivial services environment Reference data external History historyFinite state clear
  · intro entry outcome
    let basis := sparse_step_canonical_basis base capacity scalarWidth empty params within odd
      nontrivial Reference data external
    dsimp only [literal_affine_phase_frame, retained_affine_phase_frame,
      measured_phase_frame_from_pair, paid_window_phase_certificate,
      measured_affine_phase_certificate, literal_affine_phase_geometry]
    exact basis.1.down
  · intro entry outcome
    let basis := sparse_step_canonical_basis base capacity scalarWidth empty params within odd
      nontrivial Reference data external
    dsimp only [literal_affine_phase_frame, retained_affine_phase_frame,
      measured_phase_frame_from_pair, paid_window_phase_certificate,
      measured_affine_phase_certificate, literal_affine_phase_geometry,
      phase_equation_target, literal_sparse_affine_egress,
      literal_sparse_affine_remaining_reference]
    exact basis.2.down

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
