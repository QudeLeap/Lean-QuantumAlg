/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Raw
import all QuantumAlg.Components.Classical.NumberTheory.XGCD.Native.RawEngine.Size

/-!
# Static size of widened raw extended-Euclidean execution

A lexical denominator cell, one resize, and one sequencing node surround the
same fixed raw engine. Operand width affects native labels and iteration fuel,
without replicating the stored arithmetic body.
-/

namespace QuantumAlg.ClassicalRoutines.NumberTheory.Checked.Native

open XGCD.Native

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- Widening adds one native instruction and one sequence node before the raw engine. -/
lemma withWidenedXgcd_body_size (denominator : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (widened : CWriteRef ctx (.unsignedWord (width + 1))) (outputs : RawOutputs ctx (width + 1)) :
    (widenedXgcdBody (model := model) denominator modulus widened outputs).size = 62 := by
  change 1 + 1 + (rawEngine (model := model) _ _).size = _
  rw [xgcdNativeRawEngine_size]

/-- The actual widening scope also contributes to the full stored syntax. -/
lemma withWidenedXgcd_size (denominator : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (outputs : RawOutputs ctx (width + 1)) :
    (withWidenedXgcd (model := model) denominator modulus outputs).size = 63 := by
  change 1 + (widenedXgcdBody (model := model) _ _ _ _).size = _
  rw [withWidenedXgcd_body_size]

end

end QuantumAlg.ClassicalRoutines.NumberTheory.Checked.Native
