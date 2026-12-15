/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Pair.Readout.Columns
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Pair.NumericalSetup
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Pair.ObservedTest

/-! # A pair test uses the genuine schedule, frequency, arithmetic mask and final labels -/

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
  (event : Branch (Nat.add scalarWidth 4) → Bool)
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
  (test : @NormalizedVector (@SparseObservationRegister base capacity scalarWidth empty
    Reference))
  (supported : @SparseObservationPairTestSupport base capacity scalarWidth empty services
    Reference History original left right test)

-- Match the retained pair test to the measured numerics on the same reference and Store.
private def actual_sparse_pair_test :=
  let measured := @actual_sparse_pair_test_from_measured_fields base capacity scalarWidth empty
    params within odd nontrivial services environment Reference witness History historyFinite
    original event left right legal goodLeft goodRight steps initialStore test supported
  let column := @sparse_pair_readout_columns base capacity scalarWidth empty params within
    odd nontrivial services environment Reference witness History historyFinite original
    left right legal goodLeft goodRight steps initialStore test supported
  let evaluate := @sparse_pair_numerics_at_readout base capacity scalarWidth empty params
    within odd nontrivial services environment Reference witness History historyFinite original
    event left right legal goodLeft goodRight steps initialStore test supported
  let compare := @sparse_pair_restricted_fiber base capacity scalarWidth empty services Reference
    witness History original left right legal goodLeft goodRight
  let same := @PLift.down _ compare
  let numbers := evaluate column same
  fun pullback agrees =>
    let comparison := measured pullback agrees
    comparison numbers

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
