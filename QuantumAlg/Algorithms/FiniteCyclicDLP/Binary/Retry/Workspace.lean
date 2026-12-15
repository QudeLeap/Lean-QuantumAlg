/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Controller
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate
import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Index

/-!
# Physical workspace for the integer retry controller

Each input is lifted from the caller through the existing lexical allocator.
The retry count stays live through the fixed continuation so that downstream
instructions use the actual returned cursor.
-/

namespace QuantumAlg.FiniteCyclicDLP.Binary.RetryController

open Execution ClassicalWorkspace

noncomputable section

/-- Ten power-width words, one comparison latch and one narrow cursor. -/
def frameShapes (width phaseWidth : Nat) : List CShape :=
  List.replicate 10 (.unsignedWord (powerBits width phaseWidth)) ++
    [.bit, .unsignedWord (countBits width)]

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width phaseWidth : Nat}

/-- Each controller operand occupies a distinct slot of the real allocated tuple. -/
def frameOfCells (cells : Cells ctx (frameShapes width phaseWidth)) :
    Frame ctx width phaseWidth where
  loadedOrder := (cellAt cells ⟨0, by simp [frameShapes]⟩).ref
  numerator := (cellAt cells ⟨1, by simp [frameShapes]⟩).ref
  denominator := (cellAt cells ⟨2, by simp [frameShapes]⟩).ref
  prime := (cellAt cells ⟨3, by simp [frameShapes]⟩).ref
  scratch := (cellAt cells ⟨4, by simp [frameShapes]⟩).ref
  zero := (cellAt cells ⟨5, by simp [frameShapes]⟩).ref
  three := (cellAt cells ⟨6, by simp [frameShapes]⟩).ref
  miss := (cellAt cells ⟨7, by simp [frameShapes]⟩).ref
  missPower := (cellAt cells ⟨8, by simp [frameShapes]⟩).ref
  denominatorPower := (cellAt cells ⟨9, by simp [frameShapes]⟩).ref
  running := (cellAt cells ⟨10, by simp [frameShapes]⟩).ref
  count := (cellAt cells ⟨11, by simp [frameShapes]⟩).ref

private lemma indexed_keys {shapes : List CShape} (cells : Cells ctx shapes) :
    (List.ofFn fun index : Fin shapes.length => (cellAt cells index).ref.key) = cells.keys := by
  induction cells with
  | nil => rfl
  | cons head tail ih =>
      rw [List.ofFn_succ]
      change head.ref.key :: (List.ofFn fun index => (cellAt tail index).ref.key) =
        head.ref.key :: tail.keys
      rw [ih]

/-- The actual allocator provides the key separation used by the Store proofs. -/
lemma frameOfCells_distinct (cells : Cells ctx (frameShapes width phaseWidth))
    (distinct : cells.Distinct) : (frameOfCells cells).keys.Nodup := by
  change (List.ofFn fun index : Fin (frameShapes width phaseWidth).length =>
    (cellAt cells index).ref.key).Nodup
  rw [indexed_keys]
  exact Cells.workspaceCells_distinct_keys_nodup cells distinct

/-- The conservative number of classical bits allocated by the controller. -/
lemma frameShapes_classicalBits (width phaseWidth : Nat) :
    ((frameShapes width phaseWidth).map CShape.bitWidth).sum =
      10 * powerBits width phaseWidth + 1 + countBits width := by
  simp [frameShapes, CShape.bitWidth, Nat.add_assoc]
  omega

variable {model : ExecutionModel} [BitWord.Selected model]
  {caller : RuntimeCtx model.kind}

/-- Execute the controller on the lifted order and pass its real count cell
to the fixed continuation before releasing the scratch frame. -/
def withCount (order : CInputRef caller (.unsignedWord (width + 1))) (phaseWidth : Nat)
    (nextCode : ∀ {inner : RuntimeCtx model.kind}, Transport caller inner →
      CInputRef inner (.unsignedWord (countBits width)) → Circuit model inner inner) :
    Circuit model caller caller :=
  withCells caller (frameShapes width phaseWidth) fun cells _ transport _ =>
    let frame := frameOfCells cells
    (into (transport.liftInput order) frame).seq (nextCode transport (read frame.count))

end

end QuantumAlg.FiniteCyclicDLP.Binary.RetryController
