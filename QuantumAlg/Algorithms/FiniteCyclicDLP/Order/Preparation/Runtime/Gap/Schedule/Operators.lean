/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Schedule.Execution
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Schedule.Order

/-! # Ordered operator composition on the actual paid gap Stores -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    {allowAllocation : Bool}
    (atPair : SlotPair width → Circuit (ScheduleModel width oracles) ctx ctx allowAllocation)
    (record : (pair : SlotPair width) → Store ctx → Store ctx × (atPair pair).Path)
    (operator : SlotPair width → Store ctx → UnitaryOperator ctx.register)
    (source : SlotPair width → UnitaryOperator ctx.register)
    (allowed : Store ctx → Prop)

/-- Every inactive slot contributes identity, and the real next Store carries the same invariant. -/
lemma slotFoldOperator_eq_physical_list
    (enabled : SlotPair width → Bool)
    (preserves : ∀ pair store, allowed store → allowed (record pair store).1)
    (oneSlot : ∀ pair store, allowed store →
      operator pair store = if enabled pair then source pair else 1)
    (pairs : List (SlotPair width)) (store : Store ctx) (valid : allowed store) :
    slotFoldOperator atPair record operator pairs store =
      ((pairs.filter enabled).foldr (fun pair later => later * source pair) 1) := by
  induction pairs generalizing store with
  | nil => rfl
  | cons pair later inductionHypothesis =>
    change slotFoldOperator atPair record operator later (record pair store).1 *
      operator pair store = _
    rw [inductionHypothesis _ (preserves pair store valid), oneSlot pair store valid]
    cases active : enabled pair <;> simp only [List.filter_cons, active, Bool.false_eq_true,
      ↓reduceIte, List.foldr_cons, mul_one]

/-- The fixed paid list gives exactly the original chronological list of adjacent gaps. -/
lemma slotFoldOperator_eq_original_order {N : Nat} (positive : 0 < N)
    (fits : N < 2 ^ (width + 1))
    (preserves : ∀ pair store, allowed store → allowed (record pair store).1)
    (oneSlot : ∀ pair store, allowed store →
      operator pair store = if activePredicate N pair then source pair else 1)
    (store : Store ctx) (valid : allowed store) :
    slotFoldOperator atPair record operator (slotPairs width) store =
      ((List.ofFn (originalGapPair positive fits)).foldr (fun pair later => later * source pair) 1)
      := by
  rw [← slotPairs_filter_eq_original positive fits]
  exact slotFoldOperator_eq_physical_list atPair record operator source allowed (activePredicate N)
    preserves oneSlot (slotPairs width) store valid

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
