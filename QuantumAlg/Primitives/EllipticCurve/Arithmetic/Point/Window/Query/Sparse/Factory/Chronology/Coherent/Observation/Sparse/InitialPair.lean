/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Initial.Pair
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Scheduled.Pair
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Weight.ReservedWitness

/-! # The same paid reserved record supplies the actual first supported pair -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source ClassicalRoutines.EllipticCurve
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private structure InitialPairPlacement (Local Source : Register) where
  basis : Local.Index
  left : Source.Index
  right : Source.Index
  first : (Local.prod Source).Index
  last : (Local.prod Source).Index
  firstPlacement : (basis, left) = first
  lastPlacement : (basis, right) = last

private def initial_pair_placement_of_columns {Local Source : Register}
    {basis : Local.Index} {left right : Source.Index}
    {first last : (Local.prod Source).Index}
    (firstPlacement : PLift ((basis, left) = first))
    (lastPlacement : PLift ((basis, right) = last)) :
    InitialPairPlacement Local Source :=
  @InitialPairPlacement.mk Local Source basis left right first last
    firstPlacement.down lastPlacement.down

private def initial_pair_with_placement {Local Source : Register}
    (placement : InitialPairPlacement Local Source) (test : NormalizedVector Source)
    {Original : Type} [Fintype Original] (original : Original) (ready : Original → Prop) :=
  let decision := Classical.decEq Original
  let built := initial_pair_support_from_joint_ket original decision test placement.basis
    placement.left placement.right placement.first placement.last ready
  fun legal => built legal placement.firstPlacement placement.lastPlacement

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (Reference : Register)
  (witness : Input.Witness capacity scalarWidth)
  {History : Type} [Fintype History]

private abbrev OriginalPairedRecord :=
  Store (chronologicalPreparedContext base capacity scalarWidth empty) ×
    (services.HiddenState × History)

private def initial_pair_placement_at_geometry :=
  let localRegister := (chronologicalRetainedContext base capacity scalarWidth empty).register
  let paired := PairedExecutionReference scalarWidth Reference
  @initial_pair_placement_of_columns localRegister paired

private def actual_initial_pair_placement
    (store : Store (chronologicalPreparedContext base capacity scalarWidth empty))
    (left right : originalCompleteBranch scalarWidth) (first last : Reference.Index)
    (legal : rawOffsetDomain witness (store.read
      (originalStoredOffset base capacity scalarWidth empty)))
    (goodLeft : originalFirstGoodEvent witness
      (store.read (originalStoredOffset base capacity scalarWidth empty)) left = true)
    (goodRight : originalFirstGoodEvent witness
      (store.read (originalStoredOffset base capacity scalarWidth empty)) right = true) :
    InitialPairPlacement (chronologicalRetainedContext base capacity scalarWidth empty).register
      (PairedExecutionReference scalarWidth Reference) :=
  let place := @initial_pair_placement_at_geometry base capacity scalarWidth empty Reference
  let firstEq := retained_initial_pair_label base capacity scalarWidth empty witness Reference
    store left first legal goodLeft
  let lastEq := retained_initial_pair_label base capacity scalarWidth empty witness Reference
    store right last legal goodRight
  @place _ _ _ _ _ firstEq lastEq

private def initial_pair_paid_suffix_domain
    (offset : CShape.Value (PointEquality.RawPointShape capacity)) :
    Store (chronologicalRetainedContext base capacity scalarWidth empty) → Prop :=
  let total := Nat.add scalarWidth 4
  let rest := Sampling.schedule total
  @SparsePaidSuffixStore base capacity scalarWidth empty params within odd nontrivial
    witness offset rest

private def initial_original_pair_support
    (original : OriginalPairedRecord base capacity scalarWidth empty services (History := History))
    (left right : originalCompleteBranch scalarWidth) (first last : Reference.Index)
    (legal : rawOffsetDomain witness (original.1.read
      (originalStoredOffset base capacity scalarWidth empty)))
    (goodLeft : originalFirstGoodEvent witness
      (original.1.read (originalStoredOffset base capacity scalarWidth empty)) left = true)
    (goodRight : originalFirstGoodEvent witness
      (original.1.read (originalStoredOffset base capacity scalarWidth empty)) right = true)
    (test : NormalizedVector (PairedExecutionReference scalarWidth Reference)) :=
  let offset := original.1.read (originalStoredOffset base capacity scalarWidth empty)
  let count := observationReserveCount scalarWidth
  let record := reserved_observation_input (model := Call.Control.model services) 2 count original
  let admitted := @initial_pair_paid_suffix_domain base capacity scalarWidth empty params within
    odd nontrivial witness offset
  let placement := actual_initial_pair_placement base capacity scalarWidth empty Reference
    witness original.1 left right first last legal goodLeft goodRight
  let establish := @initial_pair_with_placement _ _ placement test
  let prove := @establish _ _ record (fun received => admitted received.1)
  fun (rows : ReservedObservationInitialStore base capacity scalarWidth empty params within odd
      nontrivial witness original.1) => prove rows

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
