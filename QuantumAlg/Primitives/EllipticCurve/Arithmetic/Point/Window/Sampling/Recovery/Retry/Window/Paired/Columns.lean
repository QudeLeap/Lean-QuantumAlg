/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Paired.Action
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Paired.Labels
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Paired.Preservation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Paired.Schedule

/-! # A scheduled sparse retry has the advertised phase on every good branch -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Sampling Sampling.Recovery Query.Sparse.Sequence
open Window.Source (rawOffsetDomain originalWindowPoint)
open Query.Sparse.Source.PreparedReset (FirstWindowLargeOrder)

noncomputable section

attribute [local irreducible] Sampling.windowCount actualAdmissibleBranches
  chronologicalIndex positionForWindowIndex

variable (base : RuntimeCtx .quantum) (w s : Nat) (empty : RuntimeCtx.quantumWires base = List.nil)
  (params : Arithmetic.Sparse.Parameters) (within : Nat.le (Arithmetic.Sparse.width params) w)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (R : Register) (witness : ClassicalRoutines.EllipticCurve.Input.Witness w s)
  (offset : CShape.Value (ClassicalRoutines.EllipticCurve.PointEquality.RawPointShape w))
  (modulus : @AffineFieldMatches w s params witness)
  (large : @FirstWindowLargeOrder w s witness)
  (legal : @rawOffsetDomain w s witness offset)

include modulus large legal in
private lemma sparse_retry_columns :
    (sparseRetrySchedule base w s empty params within odd nontrivial services environment R
      witness offset).columns (fun row => row ∈ actualAdmissibleBranches witness offset) := by
  rintro ⟨branch, external⟩ accepted
  have good := actual_good_branch_event witness offset branch accepted
  intro index rest H finite state ready entry mask current
  let indices := @scheduled_suffix_cons (Nat.add s 4) index rest current.1
  let stable := @retry_stable_input base w s empty params within odd nontrivial services
    environment R witness.curve.field index H finite state ready entry mask
  let read := retry_window_offset_ref base w s empty
  let reset := retry_reset_keeps_offset_key base w s empty
  let work := retry_window_work_keeps_offset base w s empty params within odd nontrivial
    (positionForWindowIndex index)
  let outputs := retry_results_keep_offset_key base w s empty
  let stableOffset := (stable read reset work).down outputs
  let carried := Eq.trans stableOffset current.2.1
  let rows := fun row : ChronologicalPosition s =>
    let operand := actualRetryPaidOperandRead base w s empty params within odd nontrivial row
    let resetFree := retry_operands_reset_free base w s empty params within odd nontrivial row
    let active := @chronologicalIndex (Nat.add s 4) (positionForWindowIndex index)
    let original := @chronologicalIndex (Nat.add s 4) row
    let workFree := retry_division_operands_work_free base w s empty params within odd nontrivial
      active original
    let free := retry_operands_outcomes_free base w s empty params within odd nontrivial row
    let kept := (stable operand resetFree workFree).down free
    let accept := divisionOperandDomain witness.curve (originalWindowPoint witness original)
    (lift_paid_row accept (PLift.up kept)).down (current.2.2 row)
  let retained := And.intro indices.2.2 (And.intro carried rows)
  let phase := @sparse_retry_phase base w s empty params within odd nontrivial services
    environment R witness offset branch external modulus large legal good index H finite
    state ready entry mask current.2.1 current.2.2
  let labels := @retry_cut_labels base w s empty params within odd nontrivial R witness
    offset branch external modulus large legal good index rest current.1
  let data := sparseRetrySchedule base w s empty params within odd nontrivial services
    environment R witness offset
  exact (labels entry.1 _ _ (data.legal rest) retained phase).down

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
