/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Finish
import all QuantumAlg.Core.Execution.Classical.Composition.Record
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Correctness
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Write

/-!
# Exact output records for independent scalar capacities

The same actual record describes every reference block, previous history,
temporary resize, and returned caller store. A sufficiently wide output
retains the complete scalar value. Neither the matched point nor a successful
scalar is supplied to the output program.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan.Finish

open Execution ClassicalWorkspace

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- Resizing to the same width preserves the entire raw word. -/
lemma resize_same {capacity : Nat} (word : CShape.Word capacity) :
    CShape.wordResize capacity word = word := by
  cases word with
  | unsignedWord value =>
      exact congrArg CShape.Value.unsignedWord (Fin.ext (Nat.mod_eq_of_lt value.isLt))

/-- A fitted cursor becomes the same natural scalar at any output width. -/
lemma resize_wordOfNat {capacity outputWidth scalar : Nat} (fits : scalar < 2 ^ capacity) :
    CShape.wordResize outputWidth (CShape.wordOfNat capacity scalar) =
      CShape.wordOfNat outputWidth scalar := by
  unfold CShape.wordResize
  rw [CShape.wordOfNat_val, CShape.wordModulus, Nat.mod_eq_of_lt fits]

variable {model : ExecutionModel} [BitWord.Selected model]
  {environment : model.Environment} {ctx : RuntimeCtx model.kind} {capacity outputWidth : Nat}

private lemma widened_actualRecord (found : CInputRef ctx .bit)
    (counter : CInputRef ctx (.unsignedWord capacity))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth))) :
    ∃ step : Store ctx → Store ctx × (widened (model := model) found counter output).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (widened (model := model) found counter output).execute environment Reference state =
          state.mapClassical (fun entry =>
            let result := step entry.1
            (result.1, (entry.2.1, (entry.2.2, result.2))))) ∧
      ∀ before : Store ctx, (step before).1 = before.write output
        (CShape.packOption (.product (before.read found)
          (CShape.wordResize outputWidth (before.read counter)))) := by
  apply withCells_actualStoreRecord_post environment ctx (scratchShapes outputWidth)
    (fun cells _ transport _ => widenedBody (transport.liftInput found)
      (transport.liftInput counter) cells.head.ref (transport.liftWrite output))
    (fun source returned => returned = source.write output
      (CShape.packOption (.product (source.read found)
        (CShape.wordResize outputWidth (source.read counter)))))
  intro inner cells distinct transport separated
  let resizeOp := ClassicalOp.wordResize capacity outputWidth inner
    (transport.liftInput counter) cells.head.ref
  let packOp := ClassicalOp.packOption inner
    (.product (transport.liftInput found) (.storage cells.head.ref.toCStorageRef))
    (transport.liftWrite output)
  let resizeCode := BitWord.instruction (execution := model) resizeOp
  let packCode := BitWord.instruction (execution := model) packOp
  let step := Circuit.sequenceStoreRecord resizeCode packCode
    (BitWord.instructionStep resizeOp) (BitWord.instructionStep packOp)
  refine ⟨step, Circuit.execute_sequenceStoreRecord resizeCode packCode environment
    (BitWord.instructionStep resizeOp) (BitWord.instructionStep packOp)
    (by
      intro reference history historyFinite initial
      exact BitWord.bitWord_instruction_execute resizeOp environment initial)
    (by
      intro reference history historyFinite initial
      exact BitWord.bitWord_instruction_execute packOp environment initial), ?_⟩
  intro source before reads
  let resized := before.applyOp resizeOp
  have retained : transport.ReadsAs source resized := by
    intro shape other
    have free : cells.head.ref.key ∉ (transport.liftInput other).storageKeys := by
      cases cells with
      | cons head tail => exact separated.1 other
    exact (Store.read_applyOp_of_not_mem_storageKeys before resizeOp
      (transport.liftInput other) free).trans (reads other)
  have resizedWord : resized.read (.storage cells.head.ref.toCStorageRef) =
      CShape.wordResize outputWidth (source.read counter) := by
    exact (Store.read_applyOp_output before resizeOp).trans
      (congrArg (CShape.wordResize outputWidth) (reads counter))
  refine ⟨source.write output (CShape.packOption (.product (source.read found)
    (CShape.wordResize outputWidth (source.read counter)))), rfl, ?_⟩
  change transport.ReadsAs _
    (resized.write (transport.liftWrite output) (CShape.packOption
      (.product (resized.read (transport.liftInput found))
        (resized.read (.storage cells.head.ref.toCStorageRef)))))
  rw [retained found, resizedWord]
  exact transport.workspaceTransport_readsAs_write retained output _

/-- The actual equal-width or resized output program has one complete caller-store record. -/
lemma into_actualRecord (found : CInputRef ctx .bit)
    (counter : CInputRef ctx (.unsignedWord capacity))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth))) :
    ∃ step : Store ctx → Store ctx × (into (model := model) found counter output).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (into (model := model) found counter output).execute environment Reference state =
          state.mapClassical (fun entry =>
            let result := step entry.1
            (result.1, (entry.2.1, (entry.2.2, result.2))))) ∧
      ∀ before : Store ctx, (step before).1 = before.write output
        (CShape.packOption (.product (before.read found)
          (CShape.wordResize outputWidth (before.read counter)))) := by
  by_cases equal : outputWidth = capacity
  · subst outputWidth
    rw [into_same]
    let op := ClassicalOp.packOption ctx (.product found counter) output
    refine ⟨BitWord.instructionStep op, ?_, ?_⟩
    · intro reference history historyFinite initial
      exact BitWord.bitWord_instruction_execute op environment initial
    · intro before
      change before.write output (CShape.packOption
        (.product (before.read found) (before.read counter))) = _
      rw [resize_same]
  · rw [into_different found counter output equal]
    exact widened_actualRecord found counter output

/-- The selected record comes from the real interpreter and actual returned caller store. -/
def record (found : CInputRef ctx .bit) (counter : CInputRef ctx (.unsignedWord capacity))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth))) :
    Store ctx → Store ctx × (into (model := model) found counter output).Path :=
  Classical.choose (into_actualRecord (environment := environment) found counter output)

/-- Every quantum-reference block and prior history follows the same actual output record. -/
lemma into_execute (found : CInputRef ctx .bit)
    (counter : CInputRef ctx (.unsignedWord capacity))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth))) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (into (model := model) found counter output).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := record (environment := environment) found counter output entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) :=
  (Classical.choose_spec (into_actualRecord (environment := environment) found counter output)).1
    Reference state

/-- The returned store changes only the actual optional-output destination. -/
lemma record_store (found : CInputRef ctx .bit)
    (counter : CInputRef ctx (.unsignedWord capacity))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth))) (before : Store ctx) :
    (record (environment := environment) found counter output before).1 = before.write output
      (CShape.packOption (.product (before.read found)
        (CShape.wordResize outputWidth (before.read counter)))) :=
  (Classical.choose_spec (into_actualRecord (environment := environment) found counter output)).2
    before

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan.Finish
