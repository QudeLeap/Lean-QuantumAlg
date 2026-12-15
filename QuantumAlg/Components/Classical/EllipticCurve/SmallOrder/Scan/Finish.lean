/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Model.BitWord.Execution
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate

/-!
# Optional scalar output at an independent public width

An equal-width result uses the original native option pack. A different
output width uses one lexical word, one native resize, and the same native
pack. The tag and cursor are existing runtime operands, never decoded as
free constructor parameters.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan.Finish

open Execution ClassicalWorkspace

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {capacity outputWidth : Nat}

/-- The resized word exists only while materializing the final optional result. -/
def scratchShapes (outputWidth : Nat) : List CShape := [.unsignedWord outputWidth]

/-- Resize the actual cursor, then pack its value with the actual match latch. -/
def widenedBody (found : CInputRef ctx .bit) (counter : CInputRef ctx (.unsignedWord capacity))
    (temporary : CWriteRef ctx (.unsignedWord outputWidth))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth))) : Circuit model ctx ctx :=
  .seq (BitWord.instruction (execution := model)
    (.wordResize capacity outputWidth ctx counter temporary))
    (BitWord.instruction (execution := model)
      (.packOption ctx (.product found (.storage temporary.toCStorageRef)) output))

/-- Allocation and release surround only the two actual output instructions. -/
def widened (found : CInputRef ctx .bit) (counter : CInputRef ctx (.unsignedWord capacity))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth))) : Circuit model ctx ctx :=
  withCells ctx (scratchShapes outputWidth) fun cells _ transport _ =>
    widenedBody (transport.liftInput found) (transport.liftInput counter) cells.head.ref
      (transport.liftWrite output)

/-- Capacity equality selects the original pack; unequal widths pay for a resized word. -/
def into (found : CInputRef ctx .bit) (counter : CInputRef ctx (.unsignedWord capacity))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth))) : Circuit model ctx ctx :=
  if equal : outputWidth = capacity then
    by
      subst outputWidth
      exact BitWord.instruction (execution := model)
        (.packOption ctx (.product found counter) output)
  else widened found counter output

/-- Equal capacities recover the original native option-pack circuit exactly. -/
lemma into_same (found : CInputRef ctx .bit) (counter : CInputRef ctx (.unsignedWord capacity))
    (output : CWriteRef ctx (.option (.unsignedWord capacity))) :
    into (model := model) found counter output =
      BitWord.instruction (execution := model)
        (.packOption ctx (.product found counter) output) := by
  unfold into
  rw [dite_eq_left rfl]

/-- Distinct capacities execute the actual two-instruction lexical conversion. -/
lemma into_different (found : CInputRef ctx .bit)
    (counter : CInputRef ctx (.unsignedWord capacity))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth)))
    (different : outputWidth ≠ capacity) :
    into (model := model) found counter output = widened found counter output := by
  unfold into
  rw [dite_eq_right different]

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan.Finish
