/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.InitialPair

/-! # Pair tests start at the actual paid record and its physical basis labels -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source ClassicalRoutines.EllipticCurve
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def place_supported_pair {Original : Type} [Fintype Original] {Local Source : Register}
    (original : Original) (decision : DecidableEq Original)
    (test : NormalizedVector (Local.prod Source))
    (placement : InitialPairPlacement Local Source) (legal : Original → Prop)
    (stored : legal original)
    (support : ∀ row, row ≠ (placement.basis, placement.left) ∧
      row ≠ (placement.basis, placement.right) → test row = 0) :
    let start := @ExecutionState.ofValue _ _ _ decision original (DensityOperator.ofPure test)
    PLift (SupportedPairRecords start placement.first placement.last legal) :=
  let initial := supported_singleton_pair_records decision original test
    (placement.basis, placement.left) (placement.basis, placement.right) legal stored support
  PLift.up (placement.firstPlacement ▸ placement.lastPlacement ▸ initial)

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (Reference : Register)
  (witness : Input.Witness capacity scalarWidth)
  {History : Type} [Fintype History]

private def full_initial_pair_schedule :
    List (Sampling.WindowIndex (Nat.add scalarWidth 4)) :=
  @schedule (Nat.add scalarWidth 4)

private def full_initial_pair_admission
    (offset : CShape.Value (PointEquality.RawPointShape capacity)) :
    Store (chronologicalRetainedContext base capacity scalarWidth empty) → Prop :=
  @SparsePaidSuffixStore base capacity scalarWidth empty params within odd nontrivial
    witness offset (full_initial_pair_schedule scalarWidth)

private def full_initial_pair_reserved_support
    (original : OriginalPairedRecord base capacity scalarWidth empty services
      (History := History)) :=
  let ctx := chronologicalPreparedContext base capacity scalarWidth empty
  let physical := (chronologicalRetainedContext base capacity scalarWidth empty).register
  let source := PairedExecutionReference scalarWidth Reference
  let count := observationReserveCount scalarWidth
  let reserve := @reserved_observation_input (Call.Control.model services) ctx History 2 count
  let record := reserve original
  @place_supported_pair _ _ physical source record (Classical.decEq _)

private def actual_full_initial_pair_support
    (original : OriginalPairedRecord base capacity scalarWidth empty services (History := History))
    (left right : originalCompleteBranch scalarWidth) (first last : Reference.Index)
    (legal : rawOffsetDomain witness (original.1.read
      (originalStoredOffset base capacity scalarWidth empty)))
    (goodLeft : originalFirstGoodEvent witness
      (original.1.read (originalStoredOffset base capacity scalarWidth empty)) left = true)
    (goodRight : originalFirstGoodEvent witness
      (original.1.read (originalStoredOffset base capacity scalarWidth empty)) right = true) :=
  let place := @full_initial_pair_reserved_support base capacity scalarWidth empty services
    Reference History (inferInstance : Fintype History) original
  let placement := @actual_initial_pair_placement base capacity scalarWidth empty Reference
    witness original.1 left right first last legal goodLeft goodRight
  let offset := original.1.read (originalStoredOffset base capacity scalarWidth empty)
  let admitted := @full_initial_pair_admission base capacity scalarWidth empty params within odd
    nontrivial witness offset
  fun test => place test placement (fun received => admitted received.1)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
