/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.State.Blocks

/-! # Complete finite matrix fibers compose without any positivity hypothesis -/

namespace QuantumAlg.Execution
noncomputable section
open scoped BigOperators

lemma mapClassicalBlocks_comp {C D E : Type} [Fintype C] [Fintype D] {R : Register}
    (first : C → D) (second : D → E) (blocks : C → HilbertOperator R) :
    mapClassicalBlocks second (mapClassicalBlocks first blocks) =
      mapClassicalBlocks (second ∘ first) blocks := by
  classical
  funext result
  unfold mapClassicalBlocks
  have distribute (middle : D) :
      (if second middle = result then
        (∑ input : C, if first input = middle then blocks input else 0) else 0) =
      ∑ input : C, if first input = middle then
        (if second middle = result then blocks input else 0) else 0 := by
    by_cases selected : second middle = result
    · simp only [selected, ite_true]
    · simp only [selected, ite_false, ite_self, Finset.sum_const_zero]
  simp_rw [distribute]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro input _
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Function.comp_apply]

end
end QuantumAlg.Execution
