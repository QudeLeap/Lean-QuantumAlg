/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.Workspace.Read

/-! # A protected caller read survives both workspace pushes and the intervening computation -/

namespace QuantumAlg.Execution.ClassicalWorkspace.AllocationSource

noncomputable section

private def pushedPaidRecordRead {kind : ProblemKind} {ctx : RuntimeCtx kind}
    (outer inner : List CShape) {shape : CShape} (read : CInputRef ctx shape) :=
  let table := terminalFrameFrom (Transport.id ctx) rfl outer
  let feedback := terminalFrameFrom (Transport.id table.1) rfl inner
  let afterTable := table.2.transport.liftInput read
  feedback.2.transport.liftInput afterTable

private lemma pushed_paid_record_keeps_read {kind : ProblemKind} {ctx : RuntimeCtx kind}
    (outer inner : List CShape) {shape : CShape} (read : CInputRef ctx shape) :
    let table := terminalFrameFrom (Transport.id ctx) rfl outer
    let afterTable := table.2.transport.liftInput read
    ∀ (initial : Store ctx) (paid : Store table.1),
      paid.read afterTable = (terminalWorkspaceStore (Transport.id ctx) rfl outer initial).read
        afterTable →
      (terminalWorkspaceStore (Transport.id table.1) rfl inner paid).read
          (pushedPaidRecordRead outer inner read) = initial.read read := by
  intro table afterTable initial paid previous
  have first := terminal_workspace_push_read (Transport.id ctx) rfl read outer initial
  have last := terminal_workspace_push_read (Transport.id table.1) rfl afterTable inner paid
  have alignFirst := congrArg (Store.read initial) (Transport.liftInput_id read)
  have alignLast := congrArg (Store.read paid) (Transport.liftInput_id afterTable)
  exact last.trans (alignLast.trans (previous.trans (first.trans alignFirst)))

end

end QuantumAlg.Execution.ClassicalWorkspace.AllocationSource
