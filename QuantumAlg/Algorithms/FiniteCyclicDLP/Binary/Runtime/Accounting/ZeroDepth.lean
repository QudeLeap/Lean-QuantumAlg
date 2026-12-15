/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.Weighted
import all QuantumAlg.Core.Base.Accounting.OracleWeight

/-! # A zero coordinate-specific critical path rules out that coordinate on the actual trace -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

private lemma cost_zero_of_depth_zero {U : Type} (weight : U → Nat) (expr : DepthExpr U)
    (none : DepthExpr.depthEval weight expr = 0) : DepthExpr.costEval weight expr = 0 := by
  induction expr with
  | id => rfl
  | atom _ => exact none
  | seq left right hLeft hRight =>
    change DepthExpr.depthEval weight left + DepthExpr.depthEval weight right = 0 at none
    rw [DepthExpr.costEval_seq, hLeft (by omega), hRight (by omega), Nat.zero_add]
  | tensor left right hLeft hRight =>
    change max (DepthExpr.depthEval weight left) (DepthExpr.depthEval weight right) = 0 at none
    have leftZero := Nat.eq_zero_of_le_zero (none ▸ le_max_left _ _)
    have rightZero := Nat.eq_zero_of_le_zero (none ▸ le_max_right _ _)
    rw [DepthExpr.costEval_tensor, hLeft leftZero, hRight rightZero, Nat.zero_add]
  | inverse _ ih => exact ih none
  | controlled _ _ ih => exact ih none
  | iterate repetitions expr ih =>
    change repetitions * DepthExpr.depthEval weight expr = 0 at none
    rcases mul_eq_zero.mp none with zero | zero
    · subst repetitions
      simp
    · rw [DepthExpr.costEval_iterate, ih zero, smul_zero]
  | indexedProduct tag repetitions start step startIH stepIH =>
    rw [DepthExpr.depthEval_indexedProduct] at none
    have first := startIH (by omega)
    have later : ∀ j : Fin repetitions, DepthExpr.costEval weight (step j) = 0 := by
      intro j
      have present := Finset.single_le_sum
        (f := fun index => DepthExpr.depthEval weight (step index)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
      exact stepIH j (by omega)
    rw [DepthExpr.costEval_indexedProduct, first]
    simp [later]

private lemma count_zero_of_depth_zero {model : ExecutionModel}
    {pre post : RuntimeCtx model.kind} {allowAllocation : Bool}
    (code : Circuit model pre post allowAllocation) (event : Resource.Event model)
    (path : code.Path) (none : code.depth (DepthExpr.indicator event) path = 0) :
    ResourcePool.count event (code.resourcePool path) = 0 := by
  rw [← ResourcePool.weightedCount_eq_count_of_indicator _ _ (fun _ => rfl),
    ← Circuit.eventDepth_weightedCost_eq]
  exact cost_zero_of_depth_zero _ _ none

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
