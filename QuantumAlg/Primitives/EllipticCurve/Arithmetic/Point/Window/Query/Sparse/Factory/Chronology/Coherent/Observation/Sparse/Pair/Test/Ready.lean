/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Pair.Measurement

/-! # Paid admission at the actual measured input on the reserved history -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source ClassicalRoutines.EllipticCurve ClassicalAlgorithms.Modular
open Query.Sparse.Source.PreparedReset
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open QuantumFourierTransform.Semiclassical.Window.Source
open scoped BigOperators

noncomputable section

attribute [local irreducible] windowSequenceDomain

section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (witness : Input.Witness capacity scalarWidth)
  {History : Type}
  (original : OriginalPairedRecord base capacity scalarWidth empty services (History := History))

private abbrev PairColumnSteps : Prop :=
  let offset : CShape.Value (PointEquality.RawPointShape capacity) :=
    @actualObservationOffset base capacity scalarWidth empty services History original
  @SparseObservedColumnSteps base capacity scalarWidth empty params within odd nontrivial
    services environment Reference witness offset

private abbrev PairColumnInitialStore : Prop :=
  ReservedObservationInitialStore base capacity scalarWidth empty params within odd
    nontrivial witness original.1

end

private def SparseActualTypedTestReady
    (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
    (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
    (within : Nat.le (Arithmetic.Sparse.width params) capacity)
    (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
    (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (original : OriginalPairedRecord base capacity scalarWidth empty services (History := History))
    (test : NormalizedVector (SparseObservationRegister base capacity scalarWidth empty
      Reference)) : Prop :=
  let retained := ReservedSparsePairHistory base capacity scalarWidth empty services History
  let finite := @sparse_pair_history_finite base capacity scalarWidth empty services History
    historyFinite
  let state := @sparse_measured_test_input base capacity scalarWidth empty services
    Reference History historyFinite original test
  @SparsePairScheduleReady base capacity scalarWidth empty params within odd nontrivial
    services environment Reference retained finite state

attribute [local irreducible] chronologicalIndex positionForWindowIndex

private lemma sparse_actual_typed_test_state_ready
    (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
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
    (steps : SparseObservedColumnSteps base capacity scalarWidth empty params within odd nontrivial
      services environment Reference witness
      (actualObservationOffset base capacity scalarWidth empty services original))
    (initialStore : ReservedObservationInitialStore base capacity scalarWidth empty params
      within odd nontrivial witness original.1)
    (test : NormalizedVector (SparseObservationRegister base capacity scalarWidth empty
      Reference))
    (supported : @SparseObservationPairTestSupport base capacity scalarWidth empty services
      Reference History original left right test) :
    @SparseActualTypedTestReady base capacity scalarWidth empty params within odd nontrivial
      services environment Reference History historyFinite original test := by
  have admitted := @sparse_actual_pair_admission base capacity scalarWidth empty params within
    odd nontrivial services environment Reference witness History historyFinite original left right
    legal goodLeft goodRight steps initialStore test supported
  exact admitted.down

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
