/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Paid.ReindexedColumns

/-! # Place the measured mask calculation at the exact paid branch labels -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source ClassicalRoutines.EllipticCurve ClassicalAlgorithms.Modular
open Query.Sparse.Source.PreparedReset
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open QuantumFourierTransform.Semiclassical.Window.Source
open scoped BigOperators

noncomputable section

attribute [local irreducible] windowSequenceDomain

private def ReindexedPairBranchIndex (scalarWidth : Nat) (Reference : Register) : Type :=
  @BranchIndex (Nat.add scalarWidth 4) Reference

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (witness : Input.Witness capacity scalarWidth)
  {History : Type}
  (original : OriginalPairedRecord base capacity scalarWidth empty services (History := History))

section ActualPair

variable (legal : @SparseObservationOffsetLegal base capacity scalarWidth empty services witness
  History original)

variable (steps : SparseObservedColumnSteps base capacity scalarWidth empty params within odd
  nontrivial services environment Reference witness
  (actualObservationOffset base capacity scalarWidth empty services original))

attribute [local irreducible] chronologicalIndex positionForWindowIndex

private def sparse_pair_phase_with_reindexed_basis
    (row : ReindexedPairBranchIndex scalarWidth Reference)
    (good : @SparseObservationAdmissible base capacity scalarWidth empty services Reference
      witness History original row) :=
  let offset := @actualObservationOffset base capacity scalarWidth empty services History original
  let admissible := @actual_good_branch_event capacity scalarWidth witness offset row.1 good
  let basis := @sparse_observation_basis_agrees base capacity scalarWidth empty services
    Reference witness History original row legal admissible
  let final := @sparse_observation_terminal_basis base capacity scalarWidth empty Reference
    witness offset row
  let phase := steps row.1 admissible row.2
  let normalize := @sparse_paid_columns_with_measured_mask base capacity scalarWidth empty
    params within odd nontrivial services environment Reference witness offset row.1 row.2 phase
  @normalize _ _ basis final

end ActualPair

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
