/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Batch.Complete

/-!
# Transparent actual record of the original nonempty batch branch

The literal branch retains its initializer, complete forward traversal,
single real XGCD computation and complete reverse traversal. The exposed
record is used to attach the proved field invariants to this same original
interpreter, with every original history and reference block preserved.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.BatchFrame

open Execution Modular.NativePower ClassicalAlgorithms.Modular

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width length : Nat}
  (frame : BatchFrame ctx width length) (spec : ModulusSpec width)
  (count : Nat) (fits : count < length)

/-- This is the literal original nonempty branch, with no change to its program or actual order. -/
def nonemptyCircuit (_spec : ModulusSpec width) (count : Nat) (fits : count < length) :
    Circuit model ctx ctx :=
  (BitWord.instruction (execution := model)
    (.wordResize width width ctx frame.one frame.work.product)).seq
    ((frame.forwardPass (model := model) count fits).seq
      ((Field.Native.Shared.coefficientIntoWord (wordRead frame.work.product)
        frame.modulus frame.work.inverse).seq (frame.reversePass count fits)))

/-- The original actual circuit has this literal branch whenever its batch is nonempty. -/
lemma circuit_eq_nonempty (nonempty : count ≠ 0) :
    frame.circuit (model := model) spec count fits = frame.nonemptyCircuit spec count fits := by
  rw [circuit, ite_eq_right nonempty]
  rfl

/-- Every actual intermediate Store and returned service state is retained in this record. -/
def nonemptyValueRecord : Store ctx × model.HiddenState →
    (Store ctx × model.HiddenState) ×
      (frame.nonemptyCircuit (model := model) spec count fits).Path :=
  frame.nonemptyRecord (environment := environment) spec count fits

/-- The exposed actual branch record keeps all original matrix blocks and arbitrary references. -/
lemma nonemptyCircuit_execute (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (frame.nonemptyCircuit (model := model) spec count fits).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := frame.nonemptyValueRecord (environment := environment) spec count fits
          (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) := by
  exact frame.nonempty_execute (environment := environment) spec count fits Reference state

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.BatchFrame
