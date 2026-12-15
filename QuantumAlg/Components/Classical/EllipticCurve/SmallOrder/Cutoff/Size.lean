/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Cutoff
import all QuantumAlg.Components.Classical.ConstantWord.Size

/-!
# Static size of the complete stored-order cutoff

Every loaded bit contributes its shift, a selected increment or identity,
and both sequential composition nodes. The two decision instructions and the
lexical workspace also count. The bound is linear in the public capacity,
independently of the stored order and the numerical value of the cutoff.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Cutoff

open Execution ClassicalWorkspace

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {capacity : Nat}

/-- Both native decision leaves and their sequential composition are stored. -/
lemma decision_size (order : CInputRef ctx (.unsignedWord (capacity + 1)))
    (bound : CWriteRef ctx (.unsignedWord (capacity + 1))) (output : CWriteRef ctx .bit) :
    (decision (model := model) order bound output).size = 3 := rfl

/-- The complete loader and decision body has a capacity-linear static syntax size. -/
lemma body_size (order : CInputRef ctx (.unsignedWord (capacity + 1)))
    (bound : CWriteRef ctx (.unsignedWord (capacity + 1))) (output : CWriteRef ctx .bit) :
    (body (model := model) order bound output).size = 4 * (capacity + 1) + 5 := by
  change 1 + (ConstantWord.circuit (model := model) bound (scanBound capacity)).size +
    (decision (model := model) order bound output).size = _
  rw [ConstantWord.constantWord_size, decision_size]
  omega

/-- The actual allocation adds one constructor to the complete stored decision syntax. -/
lemma into_size (order : CInputRef ctx (.unsignedWord (capacity + 1)))
    (output : CWriteRef ctx .bit) :
    (into (model := model) order output).size = 4 * capacity + 10 := by
  change 1 + (body (model := model) (capacity := capacity) _ _ _).size = _
  rw [body_size]
  omega

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Cutoff
