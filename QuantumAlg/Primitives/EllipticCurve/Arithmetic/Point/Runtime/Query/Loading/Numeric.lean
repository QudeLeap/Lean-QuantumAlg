/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Payload
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Loading
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Seeded

/-!
# Full input preservation through lookup and arithmetic placement

Loading changes the source field while retaining the complete other word
and workspace. The subsequent enable and stream placement preserve those
same values for every table and input label.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup

/-- The real selected input retains the workspace supplied to the same source lookup. -/
lemma loadedNumericInput_workspace {w : Nat} (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ w)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ w))
    (state : RuntimeBank.Prefix w) :
    (ordinaryNumericInput stream (highRemaining + lowWidth) bounded
      (loadedState w stream .work1 highRemaining lowWidth bounded fits table state)).1 =
      state.1 := by
  unfold ordinaryNumericInput
  rw [streamPlacement_grouping]
  exact loadedState_workspace w stream .work1 highRemaining lowWidth bounded fits table state

variable {w : Nat} (stream : Fin 2) (highRemaining lowWidth : Nat)
  (bounded : highRemaining + lowWidth ≤ 15) (fits : 2 ^ lowWidth ≤ w)

/-- The complete target word survives loading into the distinct source field. -/
lemma loadedState_target_word (occurrence : Fin 6)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ w))
    (initial : RuntimeBank.Prefix w) :
    (Window.QueryColumns.assignment occurrence).target.value
      (loadedState w stream .work1 highRemaining lowWidth bounded fits table initial).2.1 =
      (Window.QueryColumns.assignment occurrence).target.value initial.2.1 := by
  rw [loadedState_eq]
  exact Window.Query.loadedState_otherWord (Nat.le_succ w) stream .work1
    highRemaining lowWidth bounded fits table initial.2
    (Window.QueryColumns.assignment occurrence).target
    (Window.QueryColumns.assignment_target_ne occurrence)

/-- The complete original target survives the actual loading and selected-input placement. -/
lemma loadedNumericInput_target_word (occurrence : Fin 6)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ w))
    (initial : RuntimeBank.Prefix w) :
    (Window.QueryColumns.assignment occurrence).target.value
      (ordinaryNumericInput stream (highRemaining + lowWidth) bounded
        (loadedState w stream .work1 highRemaining lowWidth bounded fits table initial)).2.1 =
      (Window.QueryColumns.assignment occurrence).target.value initial.2.1 := by
  rw [ordinaryNumericInput_word]
  exact loadedState_target_word stream highRemaining lowWidth bounded fits occurrence table initial

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
