/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Mask
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.CanonicalRecordPhase
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Step.Basis
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase.At
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Entry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Scheduled.Phase.Ready
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Step.Input

/-! # The sparse phase packages its actual native frame and canonical labels -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private structure CanonicalMeasuredPhaseColumns (Entry Mask : Type) (R : Register) where
  frame : MeasuredPhaseFrame Entry Mask R
  ready : Entry → Prop
  start : R.Index
  stop : R.Index

private def CanonicalMeasuredPhaseColumns.Verified {Entry Mask : Type} {R : Register}
    (columns : CanonicalMeasuredPhaseColumns Entry Mask R) : Prop :=
  PhaseOnCanonicalBasis columns.frame columns.ready columns.start columns.stop

private def canonical_measured_column_at {Entry Mask : Type} {R : Register}
    (columns : CanonicalMeasuredPhaseColumns Entry Mask R) (verified : columns.Verified)
    (entry : Entry) (mask : Mask) (ready : columns.ready entry) :
    let measured := columns.frame.certificate entry mask
    PLift (ColumnPhaseLaw measured.operator columns.start columns.stop measured.arithmetic
      measured.incoming measured.outgoing) :=
  PLift.up (verified entry mask ready)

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

private def sparse_canonical_phase_columns (external : Reference.Index) :=
  let frame := @literal_affine_phase_frame base capacity scalarWidth empty params within odd
    nontrivial services environment Reference data History historyFinite state clear external
  let ready := @AffineEntryReady base capacity scalarWidth empty params within odd nontrivial
    services data History
  let basis := sparse_step_canonical_basis base capacity scalarWidth empty params within odd
    nontrivial Reference data external
  let start := equality_target_of_basis basis.1.down
  let stop := equality_target_of_basis basis.2.down
  CanonicalMeasuredPhaseColumns.mk frame ready start stop

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
