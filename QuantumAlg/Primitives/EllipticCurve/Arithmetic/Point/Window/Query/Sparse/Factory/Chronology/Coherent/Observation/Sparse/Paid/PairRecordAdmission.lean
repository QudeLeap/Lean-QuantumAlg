/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Pair.RecordCarrier

/-! # The actual reserved record satisfies the paid suffix admission -/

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
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (witness : Input.Witness capacity scalarWidth)
  {History : Type}
  (original : OriginalPairedRecord base capacity scalarWidth empty services (History := History))

variable (initialStore : ReservedObservationInitialStore base capacity scalarWidth empty params
  within odd nontrivial witness original.1)

include initialStore in
private lemma actual_reserved_pair_record_is_legal :
    let record := @actualObservationRecord base capacity scalarWidth empty services History original
    @sparse_paid_pair_record_legal base capacity scalarWidth empty params within odd nontrivial
      services witness History original record := by
  dsimp only [sparse_paid_pair_record_legal, sparse_observation_indices, actualObservationOffset,
    actualObservationRecord, ReservedObservationInitialStore] at initialStore ⊢
  exact initialStore

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
