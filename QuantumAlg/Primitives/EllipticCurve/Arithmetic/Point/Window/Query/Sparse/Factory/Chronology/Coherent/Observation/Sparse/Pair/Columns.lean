/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Pair.ColumnData
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.RawNative
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Ready
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Mask.Amplitude
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Phase.Ends
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Readout

/-! # Each original good row has the exact Fourier column on the reindexed native masks -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source ClassicalRoutines.EllipticCurve
open Query.Sparse.Source.PreparedReset
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def lift_final_column {R : Register} {operator : HilbertOperator R}
    {literal start finish terminal : R.Index} {incoming outgoing amplitude phase : ℂ}
    (column : ColumnPhaseLaw operator start finish amplitude incoming outgoing)
    (basis : @Eq R.Index literal start) (returned : @Eq R.Index finish terminal)
    (initial : incoming = 1) (weight : amplitude = phase) :
    PLift (ColumnPhaseLaw operator literal terminal phase 1 outgoing) :=
  PLift.up (real_column_at_initial_basis operator basis returned initial weight column)

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (witness : Input.Witness capacity scalarWidth)
  {History : Type} [historyFinite : Fintype History]
  (original : OriginalPairedRecord base capacity scalarWidth empty services (History := History))

private def SparseObservationStartsAtOne
    (branch : originalCompleteBranch scalarWidth)
    (first : Store (chronologicalRetainedContext base capacity scalarWidth empty)) : Prop :=
  sparsePairedSuffixPhase base capacity scalarWidth empty branch
    (schedule (Nat.add scalarWidth 4)) first = 1

include params within odd nontrivial in
private lemma sparse_observation_start_phase
    (branch : originalCompleteBranch scalarWidth)
    (entry : Store (chronologicalRetainedContext base capacity scalarWidth empty)) :
    SparseObservationStartsAtOne base capacity scalarWidth empty branch entry :=
  (actual_sparse_initial_phase base capacity scalarWidth empty params within odd
    nontrivial branch entry).down

private lemma sparse_observation_terminal_basis
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (row : BranchIndex (Nat.add scalarWidth 4) Reference) :
    statement_of_lifted_proof
      (sparse_observation_terminal_label base capacity scalarWidth empty Reference
        witness offset row) :=
  (sparse_observation_terminal_label base capacity scalarWidth empty Reference
    witness offset row).down

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
