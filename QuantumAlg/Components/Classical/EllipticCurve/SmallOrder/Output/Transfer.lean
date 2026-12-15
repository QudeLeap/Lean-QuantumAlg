/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Model.BitWord.Execution
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate
import all QuantumAlg.Core.Execution.Classical.Composition.Record
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Correctness
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Write

/-! # Copy the paid optional scalar into the common result using one released product cell -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Output

open Execution ClassicalWorkspace

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

local instance {A : Type} : DecidableEq A := Classical.decEq A

private def transferCells (width : Nat) : List CShape :=
  [.product .bit (.unsignedWord width)]

private def transferBody (input : CInputRef ctx (.option (.unsignedWord width)))
    (temporary : CWriteRef ctx (.product .bit (.unsignedWord width)))
    (output : CWriteRef ctx (.option (.unsignedWord width))) : Circuit model ctx ctx :=
  .seq (BitWord.instruction (execution := model) (.unpackOption ctx input temporary))
    (BitWord.instruction (execution := model)
      (.packOption ctx (.storage temporary.toCStorageRef) output))

variable (input : CInputRef ctx (.option (.unsignedWord width)))
  (output : CWriteRef ctx (.option (.unsignedWord width)))

private def transfer : Circuit model ctx ctx :=
  withCells ctx (transferCells width) fun cells _ transport _ =>
    transferBody (transport.liftInput input) cells.head.ref (transport.liftWrite output)

/-- Unpacking preserves all caller reads. Only the requested result write survives the scope. -/
private lemma transfer_record (environment : model.Environment) :
    ∃ step : Store ctx → Store ctx × (transfer (model := model) input output).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (transfer (model := model) input output).execute environment Reference state =
          state.mapClassical (fun entry =>
            let result := step entry.1
            (result.1, (entry.2.1, (entry.2.2, result.2))))) ∧
      ∀ before : Store ctx, (step before).1 = before.write output (before.read input) := by
  apply withCells_actualStoreRecord_post environment ctx (transferCells width)
    (fun cells _ transport _ =>
      transferBody (transport.liftInput input) cells.head.ref (transport.liftWrite output))
    (fun source returned => returned = source.write output (source.read input))
  intro inner cells distinct transport separated
  let unpack := ClassicalOp.unpackOption inner (transport.liftInput input) cells.head.ref
  let pack := ClassicalOp.packOption inner (.storage cells.head.ref.toCStorageRef)
    (transport.liftWrite output)
  let read := BitWord.instruction (execution := model) unpack
  let write := BitWord.instruction (execution := model) pack
  let step := Circuit.sequenceStoreRecord read write
    (BitWord.instructionStep unpack) (BitWord.instructionStep pack)
  refine ⟨step, Circuit.execute_sequenceStoreRecord read write environment
    (BitWord.instructionStep unpack) (BitWord.instructionStep pack)
    (by
      intro reference history historyFinite initial
      exact BitWord.bitWord_instruction_execute unpack environment initial)
    (by
      intro reference history historyFinite initial
      exact BitWord.bitWord_instruction_execute pack environment initial), ?_⟩
  intro source before reads
  let decoded := before.applyOp unpack
  have retained : transport.ReadsAs source decoded := by
    intro shape other
    have free : cells.head.ref.key ∉ (transport.liftInput other).storageKeys := by
      cases cells with
      | cons head tail => exact separated.1 other
    exact (Store.read_applyOp_of_not_mem_storageKeys before unpack
      (transport.liftInput other) free).trans (reads other)
  have actual : decoded.read (.storage cells.head.ref.toCStorageRef) =
      CShape.unpackOption (source.read input) :=
    (Store.read_applyOp_output before unpack).trans (congrArg CShape.unpackOption (reads input))
  refine ⟨source.write output (source.read input), rfl, ?_⟩
  change transport.ReadsAs _ (decoded.write (transport.liftWrite output)
    (CShape.packOption (decoded.read (.storage cells.head.ref.toCStorageRef))))
  rw [actual, CShape.packOption_unpackOption]
  exact transport.workspaceTransport_readsAs_write retained output _

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Output
