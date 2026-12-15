/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase.At
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase.Fields
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Measured.Certificate

/-! # Both measured providers use the real inverse-readout target and weight -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] raw_fed_measured_window_blocks raw_fed_bank_partition_blocks
  bank_source_basis measuredWindowScalar

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)
  {History : Type} [historyFinite : Fintype History]
  (state : RetainedPairedState base capacity scalarWidth empty services Reference History)

private lemma literal_affine_phase_stop_agrees
    (clear : PairedWindowClearAt base capacity scalarWidth empty params within odd nontrivial
      services Reference state data.position) (external : Reference.Index) :
    (literal_affine_phase_frame base capacity scalarWidth empty params within odd nontrivial
      services environment Reference data state clear external).FieldAgrees
      MeasuredActionProof.stop MeasuredAffineCertificate.measuredTarget := by
  intro entry outcome valid
  dsimp only [literal_affine_phase_frame, retained_affine_phase_frame,
    assemble_retained_affine_phase_frame, measured_phase_frame_from_pair,
    retained_affine_phase_native_columns, verified_affine_native_columns, measured_action_proof,
    retained_affine_phase_paid_certificate, paid_window_phase_certificate,
    paid_affine_phase_payload,
    paid_affine_payload_from_retained_rows, paid_affine_payload_from_rows,
    apply_paired_paid_affine_builder, measured_affine_certificate_build,
    measured_affine_phase_certificate, affine_basis_and_weight,
    affine_egress_columns, literal_affine_phase_geometry]

private lemma literal_affine_phase_weight_agrees
    (clear : PairedWindowClearAt base capacity scalarWidth empty params within odd nontrivial
      services Reference state data.position) (external : Reference.Index) :
    (literal_affine_phase_frame base capacity scalarWidth empty params within odd nontrivial
      services environment Reference data state clear external).FieldAgrees
      MeasuredActionProof.coefficient MeasuredAffineCertificate.weight := by
  intro entry outcome valid
  dsimp only [literal_affine_phase_frame, retained_affine_phase_frame,
    assemble_retained_affine_phase_frame, measured_phase_frame_from_pair,
    retained_affine_phase_native_columns, verified_affine_native_columns, measured_action_proof,
    retained_affine_phase_paid_certificate, paid_window_phase_certificate,
    paid_affine_phase_payload,
    paid_affine_payload_from_retained_rows, paid_affine_payload_from_rows,
    apply_paired_paid_affine_builder, measured_affine_certificate_build,
    measured_affine_phase_certificate, affine_basis_and_weight,
    affine_egress_columns, literal_affine_phase_geometry, sparse_paid_phase_stores,
    actual_paid_phase_record_stores, actual_raw_fed_bank_blocks]

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
