/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.FirstAccepted.Direct.Optional.Allocation
import all QuantumAlg.Core.Execution.Circuit.Size.Range
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Size

/-! # Stored syntax of the actual optional first-result allocator -/

namespace QuantumAlg.ClassicalRoutines.FirstAccepted.Direct.Optional.Allocation

noncomputable section

open Execution ClassicalRoutines
open scoped BigOperators

private lemma optional_selection_size {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat}
    (input : CInputRef ctx (.option (.unsignedWord width)))
    (refs : FirstAccepted.Direct.Optional.Refs ctx width) :
    (FirstAccepted.Direct.Optional.into (model := model) input refs).size = 9 := by
  simp only [FirstAccepted.Direct.Optional.into, FirstAccepted.Direct.into,
    FirstAccepted.Direct.pendingArm,
    Circuit.circuit_seq_size, Circuit.circuit_ifBit_size]; rfl

private lemma optional_fold_size {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width count : Nat}
    (inputs : Fin count → CInputRef ctx (.option (.unsignedWord width)))
    (refs : FirstAccepted.Direct.Optional.Refs ctx width) :
    (FirstAccepted.Direct.Optional.Fold.into (model := model) inputs refs).size = 1 + 10 * count :=
  by
    rw [FirstAccepted.Direct.Optional.Fold.into, Circuit.forRange_size]
    have total : (∑ _ : Fin count, (9 : Nat)) = count * 9 := by simp
    simp only [optional_selection_size, total]
    omega

private lemma optional_body_size {model : ExecutionModel} [BitWord.Selected model]
    {ctx inner : RuntimeCtx model.kind} {width count : Nat}
    (inputs : Fin count → CInputRef ctx (.option (.unsignedWord width)))
    (output : CWriteRef ctx (.option (.unsignedWord width)))
    (cells : ClassicalWorkspace.Cells inner (FirstAccepted.Direct.Optional.Allocation.shapes width))
    (transport : ClassicalWorkspace.Transport ctx inner) :
    (FirstAccepted.Direct.Optional.Allocation.body (model := model) inputs output cells
      transport).size = 10 * count + 3 := by
  rw [FirstAccepted.Direct.Optional.Allocation.body, Circuit.circuit_seq_size, optional_fold_size]
  simp only [BitWord.instruction, Circuit.circuit_classical_size]
  omega

/-- Count the original optional fold, both stored arms, and all three lexical cells. -/
private lemma into_size {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width count : Nat}
    (inputs : Fin count → CInputRef ctx (.option (.unsignedWord width)))
    (output : CWriteRef ctx (.option (.unsignedWord width))) :
    (FirstAccepted.Direct.Optional.Allocation.into (model := model) inputs output).size =
      10 * count + 6 := by
  let shapes := FirstAccepted.Direct.Optional.Allocation.shapes width
  have allocated := ClassicalWorkspace.withCells_size ctx shapes
    (fun cells _ transport _ =>
      FirstAccepted.Direct.Optional.Allocation.body (model := model) inputs output cells transport)
    (10 * count + 3) (fun cells _ transport _ => optional_body_size inputs output cells transport)
  exact allocated.trans (by
    have length : shapes.length = 3 := rfl
    omega)

end

end QuantumAlg.ClassicalRoutines.FirstAccepted.Direct.Optional.Allocation
