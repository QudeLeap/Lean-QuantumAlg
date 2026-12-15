/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Pair.Test.Ready
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Measured.Pair.Readout

/-! # Evaluate the identical measured pair at its actual admitted retained state -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source ClassicalRoutines.EllipticCurve ClassicalAlgorithms.Modular
open Query.Sparse.Source.PreparedReset
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open QuantumFourierTransform.Semiclassical.Window.Source
open scoped BigOperators

noncomputable section

attribute [local irreducible] windowSequenceDomain

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (witness : Input.Witness capacity scalarWidth)
  {History : Type} [historyFinite : Fintype History]
  (original : OriginalPairedRecord base capacity scalarWidth empty services (History := History))
  (left right : BranchIndex (Nat.add scalarWidth 4) Reference)
  (legal : @SparseObservationOffsetLegal base capacity scalarWidth empty services witness
    History original)
  (goodLeft : @SparseObservationAdmissible base capacity scalarWidth empty services Reference
    witness History original left)
  (goodRight : @SparseObservationAdmissible base capacity scalarWidth empty services Reference
    witness History original right)
  (steps : @PairColumnSteps base capacity scalarWidth empty params
    within odd nontrivial services environment Reference witness History original)
  (initialStore : @PairColumnInitialStore base capacity scalarWidth empty params
    within odd nontrivial services witness History original)
  (test : NormalizedVector (SparseObservationRegister base capacity scalarWidth empty
    Reference))
  (supported : @SparseObservationPairTestSupport base capacity scalarWidth empty services
    Reference History original left right test)

-- The derived indices read the actual measured pair on its retained state.
private def sparse_pair_readout_record :=
  let state := @sparse_measured_test_input base capacity scalarWidth empty services Reference
    History historyFinite original test
  let ready := @sparse_actual_typed_test_state_ready base capacity scalarWidth empty params within
    odd nontrivial services environment Reference witness History historyFinite original left right
    legal goodLeft goodRight steps initialStore test supported
  let entry := @actualObservationRecord base capacity scalarWidth empty services History original
  let spec := @sparse_observed_pair_field capacity scalarWidth witness
  let retainedHistory : Type :=
    @ReservedSparsePairHistory base capacity scalarWidth empty services History
  let finite : Fintype retainedHistory :=
    @sparse_pair_history_finite base capacity scalarWidth empty services History historyFinite
  let observe := @sparse_pair_measured_view base capacity scalarWidth empty params within
    odd nontrivial services environment Reference retainedHistory finite spec state entry
  let measured := observe ready
  let read := @sparse_pair_result_frequency base capacity scalarWidth empty
  let finite := @sparse_pair_measured_masks_finite base capacity scalarWidth empty params within
    odd nontrivial services
  let pack := @measured_pair_readout _ _ _ _ _ _ _ _ finite _ _ _
  let bind := @pack entry read _ measured.1
  bind measured.2

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
