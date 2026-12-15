/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Size
import all QuantumAlg.Components.Classical.ConstantWord.Size

/-! # Complete stored size of the fixed-modulus native power circuit -/

namespace QuantumAlg.ClassicalRoutines.Modular.NativePower

open Execution ClassicalAlgorithms.Modular

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width exponentWidth : Nat}

/-- The fixed-modulus circuit also stores the entire extended modulus loader. -/
public def fixedModulusCodeSize (width exponentWidth : Nat) : Nat :=
  Runtime.codeSize exponentWidth + 4 * (width + 1)

/-- The original native power counts the complete literal loader and both exponent-bit arms. -/
lemma into_size (spec : ModulusSpec width) (base : CInputRef ctx (.canonicalResidue width))
    (exponent : CInputRef ctx (.unsignedWord exponentWidth))
    (output : CWriteRef ctx (.unsignedWord width)) :
    (into (model := model) spec base exponent output).size =
      fixedModulusCodeSize width exponentWidth := by
  simp only [into, powerBody, Circuit.circuit_workspace_size, Circuit.circuit_seq_size,
    BitWord.instruction, Circuit.circuit_classical_size, ConstantWord.constantWord_size,
    Runtime.exponentCircuit_size]
  unfold fixedModulusCodeSize Runtime.codeSize
  omega

end

end QuantumAlg.ClassicalRoutines.Modular.NativePower
