/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Instruction

/-!
# Actual chronological sequences of table-row instructions

The complete native row record feeds each actual returned Store and service
state to the next slot. Its Store projection agrees with the field update
sequence when the actual retained modulus represents that field. All original
histories and quantum-reference blocks remain.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.RowInstruction

open Execution Modular.NativePower ClassicalAlgorithms.Modular

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width length : Nat}

/-- Chronological finite-word interpretation of the original indexed slots. -/
def updates (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1))) :
    (count : Nat) → (Fin count → RowInstruction ctx width length) → Store ctx → Store ctx
  | 0, _instructions, store => store
  | count + 1, instructions, store =>
      updates spec modulus count (fun index => instructions index.succ)
        ((instructions 0).update spec modulus store)

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}

/-- The original indexed circuits retain each actual predecessor's result and service state. -/
def rangeRecord (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1))) (environment : model.Environment)
    (count : Nat) (instructions : Fin count → RowInstruction ctx width length) :
    Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
      (Circuit.forRange count (fun index =>
        (instructions index).circuit (model := model) spec modulus)).Path :=
  Circuit.forRangeRecord count (fun index => (instructions index).circuit spec modulus)
    (fun index => (instructions index).record spec modulus environment)

/-- A paid retained modulus relates every chronological slot to the finite-word interpreter. -/
lemma rangeRecord_store (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1))) (environment : model.Environment)
    (count : Nat) (instructions : Fin count → RowInstruction ctx width length)
    (before : Store ctx × model.HiddenState)
    (represents : (before.1.read (wordRead modulus)).toNat = spec.modulus) :
    (rangeRecord spec modulus environment count instructions before).1.1 =
      updates spec modulus count instructions before.1 := by
  induction count generalizing before with
  | zero => rfl
  | succ count ih =>
      change (rangeRecord spec modulus environment count (fun index => instructions index.succ)
        ((instructions 0).record spec modulus environment before).1).1.1 = _
      have retained := (instructions 0).record_read_modulus spec modulus environment before
      have next := (congrArg CShape.Value.toNat retained).trans represents
      rw [ih _ _ next, record_store _ _ _ _ _ represents]
      rfl

/-- Rows without coefficient slots retain their unconditional finite-word interpretation. -/
lemma rangeRecord_store_of_coefficientFree (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1))) (environment : model.Environment)
    (count : Nat) (instructions : Fin count → RowInstruction ctx width length)
    (before : Store ctx × model.HiddenState)
    (free : ∀ index, (instructions index).CoefficientFree) :
    (rangeRecord spec modulus environment count instructions before).1.1 =
      updates spec modulus count instructions before.1 := by
  induction count generalizing before with
  | zero => rfl
  | succ count ih =>
      change (rangeRecord spec modulus environment count (fun index => instructions index.succ)
        ((instructions 0).record spec modulus environment before).1).1.1 = _
      rw [ih _ _ (fun index => free index.succ),
        record_store_of_coefficientFree _ _ _ _ _ (free 0)]
      rfl

/-- Full actual execution of the original slots preserves arbitrary incoming quantum references. -/
lemma range_execute (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1))) (environment : model.Environment)
    (count : Nat) (instructions : Fin count → RowInstruction ctx width length)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (Circuit.forRange count (fun index =>
      (instructions index).circuit (model := model) spec modulus)).execute environment Reference
      state = state.mapClassical (fun entry =>
        let result := rangeRecord spec modulus environment count instructions (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) :=
  Circuit.execute_forRangeRecord count (fun index => (instructions index).circuit spec modulus)
    environment (fun index => (instructions index).record spec modulus environment)
    (fun index => (instructions index).circuit_execute spec modulus environment) Reference state

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.RowInstruction
