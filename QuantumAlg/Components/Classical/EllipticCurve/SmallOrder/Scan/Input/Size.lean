/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Input
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Size

/-!
# Static size of bounded search from the complete input record

The adapter stores one allocation, one sequence node, and one native copy
in addition to the existing scan. Its syntax does not depend on the supplied
modulus, curve coefficients, subgroup order, or point values.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan.Input

open Execution ClassicalWorkspace

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width capacity outputWidth : Nat}

private lemma body_size (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth))) :
    (body (model := model) input modulus output).size =
      4 * capacity + 647 + (if outputWidth = capacity then 0 else 3) := by
  change 1 + 1 + (Scan.into (model := model) capacity modulus
    (EllipticCurve.Input.coefficientARef input) (EllipticCurve.Input.generatorRef input)
    (EllipticCurve.Input.targetRef input) output).size = _
  rw [Scan.into_size]
  omega

/-- Exact syntax size includes the paid copy, sequence, and fresh modulus cell. -/
lemma into_size (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth))) :
    (into (model := model) input output).size =
      4 * capacity + 648 + (if outputWidth = capacity then 0 else 3) := by
  have actual := withCells_size ctx (modulusShapes width)
    (fun cells _ transport _ =>
      body (model := model) (transport.liftInput input) cells.head.ref (transport.liftWrite output))
    (4 * capacity + 647 + (if outputWidth = capacity then 0 else 3))
    (fun cells _ transport _ => body_size (transport.liftInput input)
      cells.head.ref (transport.liftWrite output))
  exact actual.trans (by simp only [modulusShapes, List.length_cons, List.length_nil]; omega)

/-- Equal-width output retains the complete original adapter syntax size. -/
lemma into_same_size (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (output : CWriteRef ctx (.option (.unsignedWord capacity))) :
    (into (model := model) input output).size = 4 * capacity + 648 := by
  have actual := into_size (model := model) input output
  rw [ite_eq_left rfl, Nat.add_zero] at actual
  exact actual

/-- The four extra public output bits add only the real resize stage's three syntax nodes. -/
lemma into_padded_size (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (output : CWriteRef ctx (.option (.unsignedWord (capacity + 4)))) :
    (into (model := model) input output).size = 4 * capacity + 651 := by
  have different : capacity + 4 ≠ capacity := by omega
  have actual := into_size (model := model) input output
  rw [ite_eq_right different] at actual
  omega

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan.Input
