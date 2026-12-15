/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.GF2.Native.Decision
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-!
# Exact static size of the fixed Boolean decisions

Both failure and identity arms contribute to the stored syntax. The word
and bit workspace nodes remain counted even when a selected path is idle.
These counts depend on neither the matrix contents nor the word width.
-/

namespace QuantumAlg.ClassicalRoutines.GF2.Native

open Execution

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- The copy marker, clear instruction and sequence contribute three nodes. -/
lemma markFailure_size (success : CWriteRef ctx .bit) :
    (markFailure (model := model) success).size = 3 := rfl

/-- The equality instruction and both fixed arms contribute seven nodes. -/
lemma decisionTest_size (reject : Bool)
    (left right : CWriteRef ctx (.unsignedWord width)) (success flag : CWriteRef ctx .bit) :
    (decisionTest (model := model) reject left right success flag).size = 7 := by
  cases reject <;> rfl

/-- Two tests, the decrement and mask, and three sequence nodes contribute nineteen nodes. -/
lemma uniqueFreeBody_size (free zero work : CWriteRef ctx (.unsignedWord width))
    (success flag : CWriteRef ctx .bit) :
    (uniqueFreeBody (model := model) free zero work success flag).size = 19 := by
  simp only [uniqueFreeBody, Circuit.circuit_seq_size, decisionTest_size]
  rfl

/-- The two lexical cells add exactly two nodes to the complete uniqueness test. -/
lemma selectUniqueFree_size (free zero : CWriteRef ctx (.unsignedWord width))
    (success : CWriteRef ctx .bit) :
    (selectUniqueFree (model := model) free zero success).size = 21 := by
  simp only [selectUniqueFree, scopedUniqueFree, placedUniqueFree,
    Circuit.circuit_workspace_size, uniqueFreeBody_size]

/-- The nonzero test retains both actual lexical cells and both Boolean arms. -/
lemma checkCandidateNonzero_size (candidate zero : CWriteRef ctx (.unsignedWord width))
    (success : CWriteRef ctx .bit) :
    (checkCandidateNonzero (model := model) candidate zero success).size = 9 := by
  simp only [checkCandidateNonzero, scopedCandidateNonzero, placedCandidateNonzero,
    Circuit.circuit_workspace_size, decisionTest_size]

end

end QuantumAlg.ClassicalRoutines.GF2.Native
