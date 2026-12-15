/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Program
import all QuantumAlg.Components.Classical.NumberTheory.GCD.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-! # Shared stored size of the actual Shor sampler preparation -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Retained

open ClassicalRoutines

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width count : Nat}

private lemma selector_size (inputs : FirstAccepted.Inputs ctx width)
    (refs : FirstAccepted.Refs ctx width) : (FirstAccepted.circuit (model := model)
      inputs refs).size = 9 := by
  rw [FirstAccepted.circuit, Circuit.circuit_seq_size, FirstAccepted.conditionalCopy,
    Circuit.circuit_ifBit_size]
  rfl

private lemma decision_size (shared : Proposal.SharedRefs ctx width)
    (scratch : Proposal.ScratchRefs ctx width)
    (gcdResult : CWriteRef ctx (.unsignedWord (width + 1)))
    (out : CWriteRef ctx (ParameterShape width)) :
    (Decision.circuit (model := model) shared scratch gcdResult out).size = 52 := by
  have result : (Decision.chooseResult (model := model) shared scratch gcdResult).size = 7 := by
    rw [Decision.chooseResult, Circuit.circuit_ifBit_size]
    rfl
  have accepted : (Decision.acceptedBody (model := model) shared scratch gcdResult).size = 40 := by
    unfold Decision.acceptedBody
    simp only [Circuit.circuit_seq_size, NumberTheory.GCD.lexicalBody_size, result]
    rfl
  have choose : (Decision.chooseAccepted (model := model) shared scratch gcdResult).size = 42 := by
    rw [Decision.chooseAccepted, Circuit.circuit_ifBit_size]
    change 1 + (Decision.acceptedBody (model := model) shared scratch gcdResult).size + 1 = 42
    rw [accepted]
  rw [Decision.circuit, Circuit.circuit_seq_size, Circuit.circuit_seq_size, choose]
  rfl

omit [BitWord.Selected model] in
private lemma scopes_size (caller : RuntimeCtx model.kind) (width : Nat)
    (inner : Circuit model (Layout.context caller width) (Layout.context caller width)) :
    (Program.scopes caller width inner).size = 11 + inner.size := by
  unfold Program.scopes
  change 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + inner.size)))))))))) = _
  omega


end

end QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Retained
