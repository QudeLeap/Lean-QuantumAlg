/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.BranchLabel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Math
import all QuantumAlg.Util.EllipticCurve.FullRange.Branch

/-! # The same returned group fiber uses the original admissibility event and actual offset -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source FiniteCyclicDLP
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth

noncomputable section

private lemma same_actual_offset_group_element {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (legal : rawOffsetDomain witness offset) :
    (rawOffsetAffineData witness offset).2.toGroupPoint =
      witness.instanceData.basePoint.toGroupPoint ^ (rawOffsetAffineData witness offset).1 :=
  original_offset_affine_group witness _ _ (rawOffsetAffineData_spec witness offset legal).2.2.1

private def actualAdmissibleBranches {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity)) :
    Finset (originalCompleteBranch scalarWidth) :=
  let width := scalarWidth + 4
  let seed := witness.instanceData.basePoint.toGroupPoint ^ (rawOffsetAffineData witness offset).1
  admissibleBranches width (completedWindowCount width) (originalWindowSelected width)
    (originalWindowAddend (totalBits := width) witness) seed

private lemma actual_good_branch_event {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth)
    (good : branch ∈ actualAdmissibleBranches witness offset) :
    originalFirstGoodEvent witness offset branch = true := by
  classical
  apply (originalFirstGoodEvent_iff witness offset branch).mpr
  exact (Finset.mem_filter.mp good).2

private lemma equality_fiber_at_same_group_seed {G Ref : Type} [Group G]
    (width : Nat) (problem : KnownOrderProblem G) (old updated : G)
    (same : old = updated) (first last : Branch width) (leftRef rightRef : Ref) :
    (groupLabel width problem old first = groupLabel width problem old last ∧ leftRef = rightRef) ↔
    (groupLabel width problem updated first = groupLabel width problem updated last ∧
      leftRef = rightRef) := by
  subst updated
  rfl

private def terminal_good_branch_fiber {capacity scalarWidth : Nat}
    {ctx : RuntimeCtx .quantum}
    (wires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (Reference : Register)
    (left right : originalCompleteBranch scalarWidth) (legal : rawOffsetDomain witness offset)
    (leftGood : left ∈ actualAdmissibleBranches witness offset)
    (rightGood : right ∈ actualAdmissibleBranches witness offset)
    (firstRef lastRef : Reference.Index) :=
  let problem := ECDLP.Canonical.problem witness.instanceData
  let seed := witness.instanceData.basePoint.toGroupPoint ^ (rawOffsetAffineData witness offset).1
  let offsetGroup := (rawOffsetAffineData witness offset).2.toGroupPoint
  let same : offsetGroup = seed := same_actual_offset_group_element witness offset legal
  let matchGroup := equality_fiber_at_same_group_seed (scalarWidth + 4) problem offsetGroup
    seed same left right firstRef lastRef
  let actual := terminal_branch_label_fiber wires witness offset Reference left right legal
    (actual_good_branch_event witness offset left leftGood)
    (actual_good_branch_event witness offset right rightGood) firstRef lastRef
  PLift.up (actual.trans matchGroup)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
