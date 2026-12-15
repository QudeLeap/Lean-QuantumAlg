/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-!
# Static size of complete signed-coefficient reduction

Both sign-controlled alternatives are present in the stored program. The
classification, magnitude, two possible reductions and all enclosing scopes
count independently of the sign or numerical value of the input coefficient.
-/

namespace QuantumAlg.ClassicalRoutines.NumberTheory.Checked.SignedReduction.Native

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- The complete body stores classification and both arms of its two conditionals. -/
lemma signedReductionBody_size (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (work : CWriteRef ctx (.unsignedWord (signedWidth width))) (negative : CWriteRef ctx .bit)
    (remainder output : CWriteRef ctx (.unsignedWord width)) :
    (signedReductionBody (model := model) raw modulus work negative remainder output).size =
      34 := rfl

/-- Three persistent scopes enclose the complete sign-controlled reduction body. -/
lemma withSignedReduction_size (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) :
    (withSignedReduction (model := model) raw modulus output).size = 37 := by
  change 1 + (1 + (1 + (signedReductionBody (model := model) _ _ _ _ _ _).size)) = _
  rw [signedReductionBody_size]

end

end QuantumAlg.ClassicalRoutines.NumberTheory.Checked.SignedReduction.Native
