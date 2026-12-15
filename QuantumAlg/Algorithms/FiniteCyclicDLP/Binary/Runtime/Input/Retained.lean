/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Borrowed.Support
import all QuantumAlg.Core.Execution.Circuit.Restoration
import all QuantumAlg.Core.Execution.Store

/-! # Actual supported executions preserve the live borrowed order and operands -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

private lemma borrowedSlot_read_eq {kind : ProblemKind} {shape : CShape} {key : StorageKey}
    {entries : List (RuntimeEntry kind)}
    (slot : RuntimeEntrySlot (.storage key .borrowedInput shape) entries)
    (left right : Execution.Cells entries)
    (same : readBorrowedCells entries left = readBorrowedCells entries right) :
    Execution.Cells.read left slot = Execution.Cells.read right slot := by
  induction slot with
  | here =>
    exact congrArg CShape.Value.first same
  | @there head tail slot ih =>
    apply ih left.2 right.2
    cases head with
    | storage headKey role headShape =>
      cases role with
      | borrowedInput => exact congrArg CShape.Value.second same
      | workspace | retained | finalOutput => exact same
    | borrowedLayout | suppliedLayout | ownedLayout | ownedCopies => exact same

private lemma store_read_borrowed_eq {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {shape : CShape} (ref : CStorageRef ctx shape) (borrowed : ref.role = .borrowedInput)
    (left right : Store ctx) (same : left.readBorrowedClassical = right.readBorrowedClassical) :
    left.read (.storage ref) = right.read (.storage ref) := by
  rcases ref with ⟨key, role, slot⟩
  change role = .borrowedInput at borrowed
  subst role
  exact borrowedSlot_read_eq slot left.cells right.cells same

/-- Support for one borrowed value is inherited through the genuine same-context execution. -/
lemma execute_keeps_borrowed_read {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (code : Circuit model ctx ctx) (environment : model.Environment)
    (noBorrowedQuantum : ctx.borrowedQuantumWires = []) {shape : CShape}
    (ref : CStorageRef ctx shape) (borrowed : ref.role = .borrowedInput)
    (valid : shape.Value → Prop) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (prior : ∀ entry, 0 < (state.block entry).mass → valid (entry.1.read (.storage ref))) :
    ∀ entry, 0 < ((code.execute environment Reference state).block entry).mass →
      valid (entry.1.read (.storage ref)) := by
  intro entry positive
  have restored := code.borrowedRestored_of_noBorrowedQuantum environment noBorrowedQuantum
    Reference state
  obtain ⟨original, live, same⟩ := code.borrowedRestored_supported_initial Reference state
    (code.execute environment Reference state) restored entry positive
  have identity (value : ctx.borrowedClassicalShape.Value) :
      code.borrowedClassicalValueTransport value = value := by
    unfold Circuit.borrowedClassicalValueTransport
    change (Equiv.cast (rfl : ctx.borrowedClassicalShape.Value = _)) value = value
    rfl
  rw [identity] at same
  exact (store_read_borrowed_eq ref borrowed original.1 entry.1 same) ▸ prior original live

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
