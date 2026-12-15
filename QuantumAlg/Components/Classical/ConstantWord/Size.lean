/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.ConstantWord.Circuit
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-!
# Static size of native constant loading

Each stored bit contributes its shift, its increment or identity, and two
composition nodes. The final identity also counts. The complete syntax size
depends on the output width and not on the constant's numerical value.
-/

namespace QuantumAlg.ClassicalRoutines.ConstantWord

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- A bit appends one shift and one increment or identity below a sequence node. -/
lemma constantWord_append_size (output : CWriteRef ctx (.unsignedWord width)) (bit : Bool) :
    (append (model := model) output bit).size = 3 := by
  cases bit <;> rfl

/-- The stored fold includes every appended bit, every sequence node, and its final identity. -/
lemma constantWord_fold_size (output : CWriteRef ctx (.unsignedWord width)) (bits : List Bool) :
    (fold (model := model) output bits).size = 4 * bits.length + 1 := by
  induction bits with
  | nil => rfl
  | cons bit remaining ih =>
      change 1 + (append (model := model) output bit).size +
        (fold (model := model) output remaining).size = _
      rw [constantWord_append_size, ih, List.length_cons]
      omega

/-- Every fixed-width constant loader has the same complete syntax size. -/
lemma constantWord_size (output : CWriteRef ctx (.unsignedWord width)) (constant : Nat) :
    (circuit (model := model) output constant).size = 4 * width + 1 := by
  simpa only [circuit, List.length_ofFn] using
    constantWord_fold_size output (List.ofFn (constantBits width constant))

end

end QuantumAlg.ClassicalRoutines.ConstantWord
