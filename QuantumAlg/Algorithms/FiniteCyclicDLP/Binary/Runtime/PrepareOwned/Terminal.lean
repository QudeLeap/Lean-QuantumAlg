/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Source.Execution
import all QuantumAlg.Core.Execution.Classical.Workspace.Positive

/-! # The real lexical preparation reads its borrowed order in its actual terminal frame -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace AllocationSource

noncomputable section

universe u

private lemma viewTransport_reads {outer inner : RuntimeCtx .quantum}
    (view : OwnedLayoutView outer inner) (store : Store outer) :
    (viewTransport view).ReadsAs store (view.store store) := by
  intro shape input
  induction input with
  | storage ref => exact view.store_read store ref
  | product first second firstIH secondIH => exact congrArg₂ CShape.Value.product firstIH secondIH
  | fixedVector bits bitsIH => exact congrArg CShape.Value.fixedVector (funext bitsIH)
  | first input ih => exact congrArg CShape.Value.first ih
  | second input ih => exact congrArg CShape.Value.second ih
  | vectorGet input index ih => exact congrArg (fun word => word.get index) ih
  | bitsGet input index ih => exact congrArg (fun word => word.bitGet index) ih
  | wordBitGet input index ih => exact congrArg (fun word => word.wordBitGet index) ih

private def SupportedRead {caller inner : RuntimeCtx .quantum} {shape : CShape}
    (lift : Transport caller inner) (read : CInputRef caller shape) (accept : shape.Value → Prop)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State inner Reference History) : Prop :=
  ∀ entry, 0 < (state.block entry).mass → accept (entry.1.read (lift.liftInput read))

/-- Real lexical pushes preserve an existing supported order word, with all reference labels. -/
lemma prepareOwned_terminal_read {caller : RuntimeCtx .quantum} (geometry : Geometry)
    {shape : CShape} (observed : CInputRef caller shape) (accept : shape.Value → Prop)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State caller Reference History)
    (fixed : ∀ entry, 0 < (state.block entry).mass → accept (entry.1.read observed)) :
    let frame := terminalFrameFrom (Transport.id caller) rfl (prepareOwnedShapes geometry)
    SupportedRead frame.2.transport observed accept Reference
      (terminalStateFrom (Transport.id caller) rfl Reference (prepareOwnedShapes geometry)
        state) := by
  dsimp only
  apply terminalState_allowed (Transport.id caller) rfl Reference
    (fun {_} lift current => SupportedRead lift observed accept Reference current)
  · intro inner lift key shape fresh current allowed entry positive
    rw [Transport.liftInput_underWorkspace]
    exact State.pushWorkspace_positive_read current key shape fresh (lift.liftInput observed)
      accept allowed entry positive
  · intro entry positive
    rw [Transport.liftInput_id]
    exact fixed entry positive

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]
    {caller : RuntimeCtx .quantum}
    (before after : List (RuntimeEntry .quantum)) (key : StorageKey)
    (owned : caller.entries = before ++ .ownedLayout key geometry.layout :: after)
    (order : CInputRef caller (.unsignedWord (geometry.orderWidth + 1)))
    (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)

private abbrev prepBody :
    ∀ {inner : RuntimeCtx .quantum}
      (cells : Cells inner (prepareOwnedShapes geometry)), cells.Distinct →
      (lift : Transport caller inner) → cells.TransportSeparated lift →
      caller.quantumWires = inner.quantumWires → WorkspacePrefix caller inner →
        Circuit (geometry.model G) inner inner :=
  fun {inner} cells distinct lift separated same extension =>
    prepareOwnedBody geometry G before after key owned order fits (inner := inner)
      cells distinct lift separated same extension

private def prepTerminalCircuit :=
  terminalCircuit (model := geometry.model G) (outer := caller) (ctx := caller)
    (Transport.id caller) rfl (prepareOwnedShapes geometry)
    (prepBody geometry G before after key owned order fits)


end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
