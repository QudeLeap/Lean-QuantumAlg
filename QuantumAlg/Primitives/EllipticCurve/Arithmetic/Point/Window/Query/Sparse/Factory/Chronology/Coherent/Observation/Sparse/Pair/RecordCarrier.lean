/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Pair.Measurement

/-! # The paid suffix store predicate for the retained entry -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source ClassicalRoutines.EllipticCurve ClassicalAlgorithms.Modular
open Query.Sparse.Source.PreparedReset
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open QuantumFourierTransform.Semiclassical.Window.Source
open scoped BigOperators

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  (services : ClassicalOracleModel)
  (witness : Input.Witness capacity scalarWidth)
  {History : Type}
  (original : OriginalPairedRecord base capacity scalarWidth empty services (History := History))

private def SparsePairRecordedEntry : Type :=
  let retained := ReservedSparsePairHistory base capacity scalarWidth empty services History
  @AffinePointNativeRecord (chronologicalRetainedContext base capacity scalarWidth empty)
    services retained

private def sparse_paid_pair_record_legal
    (entry : @SparsePairRecordedEntry base capacity scalarWidth empty services History) : Prop :=
  let indices := sparse_observation_indices scalarWidth
  let offset := @actualObservationOffset base capacity scalarWidth empty services History original
  let paid := @SparsePaidSuffixStore base capacity scalarWidth empty params within odd nontrivial
    witness offset indices
  paid entry.1

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
