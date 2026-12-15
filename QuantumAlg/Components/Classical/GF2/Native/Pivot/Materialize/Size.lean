/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.GF2.Native.Pivot.Materialize
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-!
# Static size of the two pivot-mask scopes

Each repeated shift stores its body once. Both mask lifetimes, all native
instructions and every sequencing constructor contribute to the syntax size.
-/

namespace QuantumAlg.ClassicalRoutines.GF2.Native

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {rowCount width : Nat}

/-- The row mask includes loading, both writes and its one lexical scope. -/
lemma materializePivotRow_size (used : CWriteRef ctx (.unsignedWord rowCount))
    (rows : CWriteRef ctx (.fixedVector width (.unsignedWord rowCount)))
    (pivot : Fin rowCount) (column : Fin width) :
    (materializePivotRow (model := model) used rows pivot column).size = 11 := rfl

/-- The column mask includes loading, its write and its one lexical scope. -/
lemma materializePivotColumn_size (output : CWriteRef ctx (.unsignedWord width))
    (column : Fin width) :
    (materializePivotColumn (model := model) output column).size = 9 := rfl

end

end QuantumAlg.ClassicalRoutines.GF2.Native
