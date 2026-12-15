/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Selector
import all QuantumAlg.Components.Gates.ClassicalMask.Selector

/-!
# The two stored shapes accepted by a fixed mask correction

The form records only a classical operand's shape. Both forms compile to the
same sealed selector, with no new runtime instruction or value-dependent code.
-/

namespace QuantumAlg.Gate.ClassicalMask.Selector

open Execution

/-- The two actual stored representations admitted by a correction leaf. -/
public inductive Form where
  /-- One Boolean cell, including a paid copied bit. -/
  | bit
  /-- One actual binary measurement outcome. -/
  | outcome

namespace Form

/-- The original shape retained by this operand form. -/
@[expose] public def shape : Form → CShape
  | .bit => .bit
  | .outcome => .finite 2

/-- Read the selected arm from the original value of its exact shape. -/
@[expose] public def test : (form : Form) → CShape.Value form.shape → Bool
  | .bit, value => value.toBool
  | .outcome, value => decide (value.toFin = 1)

/-- Keep the actual reference while choosing the corresponding fixed conditional form. -/
@[expose] public def select {ctx : RuntimeCtx .quantum} :
    (form : Form) → CInputRef ctx form.shape → Selector ctx
  | .bit, input => .bit input
  | .outcome, input => .outcome input

/-- Selecting either stored representation reads exactly its original typed value. -/
public lemma select_isSet {ctx : RuntimeCtx .quantum} (form : Form)
    (input : CInputRef ctx form.shape) (store : Store ctx) :
    (form.select input).isSet store = form.test (store.read input) := by
  cases form <;> rfl

end Form

end QuantumAlg.Gate.ClassicalMask.Selector
