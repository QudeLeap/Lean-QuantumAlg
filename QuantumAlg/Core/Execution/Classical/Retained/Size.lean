/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Classical.Retained.Cells
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Core.Execution.Classical.Retained.Cells
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import Lean.Elab.Tactic.Omega

/-! # Static size of a heterogeneous retained bank -/

namespace QuantumAlg.Execution.RetainedCells

/-- One retain and one sequencing node per shape precede the final empty circuit. -/
public lemma allocate_size {model : ExecutionModel} (ctx : RuntimeCtx model.kind)
    (shapes : List CShape) :
    (allocate (model := model) ctx shapes).size = 2 * shapes.length + 1 := by
  induction shapes with
  | nil => rfl
  | cons shape rest ih =>
      rw [allocate, Circuit.circuit_seq_size, Circuit.circuit_retain_size, ih, List.length_cons]
      omega

end QuantumAlg.Execution.RetainedCells
