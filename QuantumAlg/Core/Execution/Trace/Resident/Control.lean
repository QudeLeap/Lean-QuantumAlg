/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Trace.Resident
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Record
import all QuantumAlg.Core.Execution.Measurement.Cells.Bounds

/-! # Classical peaks under branches, repeated circuits and retained measurements -/

namespace QuantumAlg.Circuit.ClassicalBound

noncomputable section

open Execution

variable {model : ExecutionModel} {ctx post : RuntimeCtx model.kind} {alloc : Bool}
  {limit : Nat}

lemma branches (input : CInputRef ctx .bit) {left right : Circuit model ctx post alloc}
    (yes : left.ClassicalBound limit) (no : right.ClassicalBound limit) :
    (Circuit.ifBit input left right).ClassicalBound limit := by
  intro path
  cases path with
  | inl child => exact yes child
  | inr child => exact no child

lemma range (count : Nat) (body : Fin count → Circuit model ctx ctx alloc)
    (entry : ctx.residentSpace .classicalBits ≤ limit)
    (fits : ∀ index, (body index).ClassicalBound limit) :
    (Circuit.forRange count body).ClassicalBound limit := by
  induction count with
  | zero => exact identity entry
  | succ n ih => exact (fits 0).seq (ih (fun index => body index.succ) (fun i => fits i.succ))

lemma reserve (ctx : RuntimeCtx model.kind) (dimension : ℕ+) (count : Nat) :
    (MeasurementCells.allocate (model := model) ctx dimension count).ClassicalBound
      ((MeasurementCells.context ctx dimension count).residentSpace .classicalBits) := by
  intro path
  exact MeasurementCells.allocate_peakResidentSpace (model := model) ctx dimension count
    path .classicalBits

lemma retain (ctx : RuntimeCtx model.kind) (key : StorageKey) (shape : CShape)
    (fresh : key ∉ ctx.keys) :
    (Circuit.retain (model := model) ctx key shape fresh).ClassicalBound
      ((ctx.addRetained key shape fresh).residentSpace .classicalBits) := by
  intro path
  exact (congrArg (· .classicalBits)
    (Circuit.peakResidentSpace_retain (model := model) key shape fresh path)).le

end

end QuantumAlg.Circuit.ClassicalBound
