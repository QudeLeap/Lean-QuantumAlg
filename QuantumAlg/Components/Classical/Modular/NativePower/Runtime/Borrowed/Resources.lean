/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Borrowed
import all QuantumAlg.Core.Execution.Trace.Bounds

/-! # Actual lexical space of power with a borrowed divisor -/

namespace QuantumAlg.ClassicalRoutines.Modular.NativePower.Runtime.Borrowed

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width exponentWidth : Nat}

def scratch (kind : ProblemKind) (width : Nat) : SpacePool kind :=
  SpacePool.ofShape (.bits (7 * width + 1))

lemma into_visited_space (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (into (model := model) modulus base exponent output).Path)
    (visited : RuntimeCtx model.kind)
    (present : visited ∈
      (into (model := model) modulus base exponent output).visitedContexts path) :
    visited.residentSpace ≤ ctx.residentSpace + scratch model.kind width ∧
      visited.auxiliarySpace ≤ ctx.auxiliarySpace + scratch model.kind width := by
  have choices := into_visited modulus base exponent output path visited present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at choices
  rcases choices with rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor <;> intro axis <;> cases model <;> cases axis <;>
      simp [scratch, baseCtx, powerCtx, productCtx, divisionCtx, divisionShape,
        SpacePool.ofShape] <;> omega

/-- Both actual peaks include both physical scratch words and the original borrowed tuple. -/
lemma into_space_le (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (into (model := model) modulus base exponent output).Path) :
    (into (model := model) modulus base exponent output).peakResidentSpace path ≤
        ctx.residentSpace + scratch model.kind width ∧
      (into (model := model) modulus base exponent output).peakAuxiliarySpace path ≤
        ctx.auxiliarySpace + scratch model.kind width := by
  constructor
  · apply Circuit.peakResidentSpace_le_of_visited
    intro visited present
    exact (into_visited_space modulus base exponent output path visited present).1
  · apply Circuit.peakAuxiliarySpace_le_of_visited
    intro visited present
    exact (into_visited_space modulus base exponent output path visited present).2

end

end QuantumAlg.ClassicalRoutines.Modular.NativePower.Runtime.Borrowed
