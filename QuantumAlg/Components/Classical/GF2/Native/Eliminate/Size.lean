/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.GF2.Native.Eliminate
import all QuantumAlg.Core.Execution.Circuit.Size.Range

/-!
# Independent static size of selected-pivot elimination

Each nonpivot target stores one Boolean selector, its row-XOR instruction,
and its identity arm. The expanded target range includes every such body,
every sequencing node, and its terminal identity.
-/

namespace QuantumAlg.ClassicalRoutines.GF2.Native

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {rowCount width : Nat}

/-- Both fixed arms count, even when the stored bit selects identity. -/
lemma gf2EliminateTarget_size_le
    (matrix : CWriteRef ctx (.fixedVector rowCount (.unsignedWord width)))
    (pivot target : Fin rowCount) (column : Fin width) :
    (eliminateTarget (model := model) matrix pivot target column).size ≤ 3 := by
  unfold eliminateTarget
  split
  · change 1 ≤ 3
    decide
  · exact le_rfl

/-- The whole expanded pass has an independent linear static bound in the row count. -/
lemma gf2EliminateWithPivot_size_le
    (matrix : CWriteRef ctx (.fixedVector rowCount (.unsignedWord width)))
    (pivot : Fin rowCount) (column : Fin width) :
    (eliminateWithPivot (model := model) matrix pivot column).size ≤ 4 * rowCount + 1 := by
  simpa only [eliminateWithPivot, Nat.reduceAdd, Nat.mul_comm, Nat.add_comm] using
    Circuit.forRange_size_le rowCount 3
      (fun target => eliminateTarget (model := model) matrix pivot target column)
      (fun target => gf2EliminateTarget_size_le matrix pivot target column)

end QuantumAlg.ClassicalRoutines.GF2.Native
