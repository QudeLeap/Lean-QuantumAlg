/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.GF2.Native.Retained
import all QuantumAlg.Components.Classical.GF2.Native.Size
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Size.Bounds

/-!
# Independent static size of retained GF(2) recovery

All seven actual lexical cells, the retained optional result and the joining
sequence are counted in addition to the entire same-context reducer.
-/

namespace QuantumAlg.ClassicalRoutines.GF2.Native

open Execution ClassicalWorkspace

noncomputable section

/-- Dimension-only size allowance for recovery with its real retained output. -/
public def recoveryCodeSize (rowCount width : Nat) : Nat :=
  4 * rowCount * rowCount * width + 64 * rowCount * width +
    21 * rowCount + 14 * width + 71

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {rowCount width : Nat}

/-- The seven actual workspaces surround the complete bounded reducer. -/
lemma withState_size_le (input : CInputRef ctx (.fixedVector rowCount (.bits width)))
    (output : CWriteRef ctx (.option (.unsignedWord width))) :
    (withState (model := model) input output).size ≤ 7 + intoCodeSize rowCount width := by
  apply withCells_size_le ctx (stateShapes rowCount width) _ (intoCodeSize rowCount width)
  intro inner cells distinct transport separated
  exact into_size_le (model := model) (transport.liftInput input)
    cells.tail.tail.tail.tail.tail.head.ref cells.tail.tail.tail.tail.head.ref
    cells.tail.tail.tail.tail.tail.tail.head.ref cells.tail.tail.tail.head.ref
    cells.tail.tail.head.ref cells.tail.head.ref cells.head.ref (transport.liftWrite output)

/-- Retention and its sequence node complete the independent recovery allowance. -/
lemma retainedCircuit_size_le (input : CInputRef ctx (.fixedVector rowCount (.bits width)))
    (key : StorageKey) (fresh : key ∉ ctx.keys) :
    (retainedCircuit (model := model) input key fresh).size ≤ recoveryCodeSize rowCount width := by
  have body := withState_size_le (model := model)
    (input.underRetained key (.option (.unsignedWord width)) fresh)
    (CWriteRef.retainedHead ctx key (.option (.unsignedWord width)) fresh)
  change 1 + 1 + (withState (model := model)
    (input.underRetained key (.option (.unsignedWord width)) fresh)
    (CWriteRef.retainedHead ctx key (.option (.unsignedWord width)) fresh)).size ≤ _
  unfold intoCodeSize at body
  unfold recoveryCodeSize
  omega

end

end QuantumAlg.ClassicalRoutines.GF2.Native
