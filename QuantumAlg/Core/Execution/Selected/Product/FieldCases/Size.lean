/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Selected.Product.FieldCases
import all QuantumAlg.Core.Execution.Selected.WordTree

/-! # Independent literal ceilings for stored first-word cases -/

namespace QuantumAlg.Circuit

open Execution

noncomputable section

variable {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
  {allowAllocation : Bool}

namespace WordTree

/-- Every one of the stored word leaves contributes to the static ceiling. -/
lemma armSize_le (width : Nat)
    (arms : Label width → Circuit model pre post allowAllocation)
    (limit : Nat) (bounded : ∀ label, (arms label).size ≤ limit) :
    armSize width arms ≤ 2 ^ width * limit := by
  induction width with
  | zero =>
      simpa only [armSize, pow_zero, Nat.one_mul] using bounded ()
  | succ width ih =>
      change armSize width (fun tail => arms (true, tail)) +
        armSize width (fun tail => arms (false, tail)) ≤ 2 ^ (width + 1) * limit
      rw [pow_succ, Nat.mul_two, Nat.add_mul]
      exact Nat.add_le_add
        (ih (fun tail => arms (true, tail)) (fun tail => bounded (true, tail)))
        (ih (fun tail => arms (false, tail)) (fun tail => bounded (false, tail)))

end WordTree

namespace ProductFieldCases

/-- Stored tags and internal comparisons are charged in addition to every original arm. -/
lemma code_size_le {width : Nat} (parameter : CInputRef pre (ProductTag.Parameter width))
    (arms : Fin (2 ^ width) → Circuit model pre post allowAllocation)
    (limit : Nat) (bounded : ∀ index, (arms index).size ≤ limit) :
    (code parameter arms).size ≤ 2 ^ width + 1 + 4 * (width + 1) + 2 ^ width * limit := by
  rw [code_size]
  exact Nat.add_le_add_left (WordTree.armSize_le width _ limit
    (fun label => bounded (wordEquiv width label))) _

end ProductFieldCases

end

end QuantumAlg.Circuit
