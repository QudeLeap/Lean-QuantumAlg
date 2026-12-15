/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Fiber.Outer
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.ChronologicalLabel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.CutLabel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Head
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.InitialBasis
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.PlacedInput

/-! # The actual affine and source coordinates determine the joint branch label at each cut -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
open QuantumAlg.EllipticCurve.FullRange.FreeWidth

noncomputable section

private lemma initial_source_cut_label (width : Nat) (label : (PairedWindowSource width).Index) :
    sourceCutAt width 0 label = label := by
  apply (cut_label_eq_canonical (pairedSourceCoordinates width)
    (chronologicalSourceOffset width 0) label label ?_).symm
  intro bit
  rw [chronological_source_offset_initial]
  exact (ite_eq_right (Nat.not_lt_zero bit.val)).symm

private def pointBranchLabel {capacity scalarWidth : Nat} {ctx : RuntimeCtx .quantum}
    (wires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (Reference : Register) (processed : Nat)
    (branch : originalCompleteBranch scalarWidth) (reference : Reference.Index) :
    (ctx.register.prod (PairedExecutionReference scalarWidth Reference)).Index :=
  (rawPointBasis (capacity := capacity) wires (affinePrefixRaw witness offset branch processed),
    (sourceCutAt (scalarWidth + 4) processed branch, reference))

private lemma terminal_source_cut (width : Nat) (branch : (PairedWindowSource width).Index) :
    CutLabel (pairedSourceCoordinates width) (width + width) branch
      (sourceCutAt width (completedWindowCount width) branch) := by
  let source := pairedSourceCoordinates width
  let count := completedWindowCount width
  let label := sourceCutAt width count branch
  let holds := fun cut => CutLabel source cut branch label
  exact (congrArg holds (chronological_source_offset_final width)).mp
    (canonical_cut_label_spec source _ branch)

private lemma same_pair_iff {A B : Type} (first last : A) (left right : B) :
    ((first, left) : A × B) = (last, right) ↔ first = last ∧ left = right :=
  ⟨fun equal => ⟨congrArg Prod.fst equal, congrArg Prod.snd equal⟩,
    fun fields => Prod.ext fields.1 fields.2⟩

private lemma terminal_point_branch_fiber
    {Physical Reference : Register} (width : Nat)
    (left right : (PairedWindowSource width).Index)
    (before after : Physical.Index) (first last : Reference.Index) :
    ((before, (sourceCutAt width (completedWindowCount width) left, first)) :
      (Physical.prod ((PairedWindowSource width).prod Reference)).Index) =
      (after, (sourceCutAt width (completedWindowCount width) right, last)) ↔
      before = after ∧ first = last := by
  have noAux := terminal_cut_pair_fiber (Physical := Physical) (Reference := Reference)
    (pairedSourceCoordinates width) left right _ _ (terminal_source_cut width left)
    (terminal_source_cut width right) before after first last
  exact noAux.trans (same_pair_iff before after first last)

private lemma terminal_branch_label_fiber {capacity scalarWidth : Nat}
    {ctx : RuntimeCtx .quantum}
    (wires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (Reference : Register)
    (left right : originalCompleteBranch scalarWidth) (legal : rawOffsetDomain witness offset)
    (leftGood : originalFirstGoodEvent witness offset left = true)
    (rightGood : originalFirstGoodEvent witness offset right = true)
    (firstRef lastRef : Reference.Index) :
    let width := scalarWidth + 4
    let complete := completedWindowCount width
    let problem := ECDLP.Canonical.problem witness.instanceData
    let seed := (rawOffsetAffineData witness offset).2.toGroupPoint
    pointBranchLabel (capacity := capacity) (ctx := ctx) wires witness offset Reference complete
        left firstRef =
      pointBranchLabel (capacity := capacity) (ctx := ctx) wires witness offset Reference complete
        right lastRef ↔
      groupLabel width problem seed left = groupLabel width problem seed right ∧
        firstRef = lastRef := by
  intro width complete problem seed
  let initial := rawPointBasis (capacity := capacity) wires
    (affinePrefixRaw witness offset left complete)
  let final := rawPointBasis (capacity := capacity) wires
    (affinePrefixRaw witness offset right complete)
  have noAux := terminal_point_branch_fiber (Physical := ctx.register) (Reference := Reference)
    width left right initial final firstRef lastRef
  have same := terminal_outer_affine_fiber wires witness offset left right legal
    leftGood rightGood
  exact noAux.trans (and_congr same Iff.rfl)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
