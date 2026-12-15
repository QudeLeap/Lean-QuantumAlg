/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Workspace
import all QuantumAlg.Core.Execution.State.Blocks

/-!
# Complete predicted blocks through one actual classical workspace

The child prediction receives the bounded state after the actual workspace
push. Exit is the complete finite fiber sum of its actual pop-record map.
Correctness needs the child equation only on this one pushed state.
-/

namespace QuantumAlg.Execution.ClassicalWorkspace

noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A

/-- The complete returned classical record and quantum matrix of a fixed circuit. -/
abbrev CircuitBlocks {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (code : Circuit model ctx ctx) (Reference : Register) (History : Type) :=
  (Store ctx × (model.HiddenState × (History × code.Path))) →
    HilbertOperator (ctx.register.prod Reference)

/-- Predict the real push/body/pop using child matrix data, without executing that child. -/
def workspaceBlocks {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    (code : Circuit model (ctx.addWorkspace key shape fresh)
      (ctx.addWorkspace key shape fresh))
    (Reference : Register) {History : Type} [Fintype History]
    (bodyBlocks : State (ctx.addWorkspace key shape fresh) Reference
      (model.HiddenState × History) → CircuitBlocks code Reference History)
    (state : State ctx Reference (model.HiddenState × History)) :
    CircuitBlocks (Circuit.workspace ctx key shape fresh code) Reference History :=
  mapClassicalBlocks
    (fun entry => (Store.popWorkspace key shape fresh entry.1, entry.2))
    (bodyBlocks (state.pushWorkspace key shape fresh))

/-- A child equation on the actual pushed state determines every complete parent block. -/
lemma workspaceBlocks_actual {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    (code : Circuit model (ctx.addWorkspace key shape fresh)
      (ctx.addWorkspace key shape fresh))
    (Reference : Register) {History : Type} [Fintype History]
    (bodyBlocks : State (ctx.addWorkspace key shape fresh) Reference
      (model.HiddenState × History) → CircuitBlocks code Reference History)
    (environment : model.Environment)
    (state : State ctx Reference (model.HiddenState × History))
    (actual : (fun returned =>
      ((code.execute environment Reference (state.pushWorkspace key shape fresh)).block
        returned).matrix) = bodyBlocks (state.pushWorkspace key shape fresh)) :
    (fun returned =>
      (((Circuit.workspace ctx key shape fresh code).execute environment Reference state).block
        returned).matrix) = workspaceBlocks key shape fresh code Reference bodyBlocks state := by
  rw [Circuit.execute_workspace]
  let finished := code.execute environment Reference (state.pushWorkspace key shape fresh)
  let atParent : ExecutionState
      (Store (ctx.addWorkspace key shape fresh) ×
        (model.HiddenState × (History × code.Path))) (ctx.register.prod Reference) := finished
  let pop := fun entry : Store (ctx.addWorkspace key shape fresh) ×
      (model.HiddenState × (History × code.Path)) =>
    (Store.popWorkspace key shape fresh entry.1, entry.2)
  have released := State.state_popWorkspace_as_mapClassical key shape fresh Reference finished
  have source : (fun returned => (atParent.block returned).matrix) =
      bodyBlocks (state.pushWorkspace key shape fresh) := actual
  exact (congrArg (fun output : State ctx Reference
      (model.HiddenState × (History × code.Path)) =>
        fun returned => (output.block returned).matrix) released).trans
    ((mapClassicalBlocks_actual atParent pop).trans
      (congrArg (mapClassicalBlocks pop) source))

end
end QuantumAlg.Execution.ClassicalWorkspace
