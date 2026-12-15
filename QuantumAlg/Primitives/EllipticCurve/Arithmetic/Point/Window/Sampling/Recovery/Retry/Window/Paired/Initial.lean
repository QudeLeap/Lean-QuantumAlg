/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.BranchLabel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.InitialBasis
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.ReachablePair
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Initial

/-! # The actual loaded retry point is the initial label of each physically admitted test column -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source
open ClassicalRoutines.EllipticCurve
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = [])

private def retry_raw_point_basis
    (store : Store (RetryContext base capacity scalarWidth empty)) :
    (RetryContext base capacity scalarWidth empty).register.Index :=
  let raw := retryRawWrite base capacity scalarWidth empty
  Initialization.Stored.basis (Factory.Prepared.layout capacity)
    (retryPhysicalWires base capacity scalarWidth empty)
    (originalOffsetBlank (store.read (.storage raw.toCStorageRef)))

private lemma retry_initial_pair_labels_agree {Local Source External : Type}
    {first last : Local} {left right : Source} (external : External)
    (point : first = last) (source : left = right) :
    (first, (left, external)) = (last, (right, external)) :=
  Prod.ext point (congrArg (fun entry => (entry, external)) source)

private def retry_loaded_initial_label
    (base : RuntimeCtx .quantum) {capacity scalarWidth : Nat}
    (empty : base.quantumWires = [])
    (witness : Input.Witness capacity scalarWidth) (Reference : Register)
    (store : Store (RetryContext base capacity scalarWidth empty))
    (branch : originalCompleteBranch scalarWidth) (external : Reference.Index)
    (legal : rawOffsetDomain witness
      (store.read (.storage (retryRawWrite base capacity scalarWidth empty).toCStorageRef)))
    (good : originalFirstGoodEvent witness
      (store.read (.storage (retryRawWrite base capacity scalarWidth empty).toCStorageRef))
        branch = true) :=
  let width := Nat.add scalarWidth 4
  let ctx := RetryContext base capacity scalarWidth empty
  let raw := store.read (.storage (retryRawWrite base capacity scalarWidth empty).toCStorageRef)
  let wires := retryPhysicalWires base capacity scalarWidth empty
  let rawEq := affine_prefix_raw_initial witness raw branch legal good
  let placed := @rawPointBasis capacity ctx wires
  let point : retry_raw_point_basis base capacity scalarWidth empty store =
      placed (affinePrefixRaw witness raw branch 0) := congrArg placed rawEq
  let first := retry_initial_pair_labels_agree external point
    (initial_source_cut_label width branch).symm
  let final := @pointBranchLabel capacity scalarWidth ctx wires witness raw Reference
  let changed := congrArg (fun cut => final cut branch external)
    (primary_schedule_consumed_zero width)
  PLift.up (first.trans changed.symm)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
