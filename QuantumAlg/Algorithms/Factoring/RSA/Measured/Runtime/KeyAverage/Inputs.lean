/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Borrowed.Run
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Core.Algorithm.ExecutionState
import all QuantumAlg.Core.Execution.Store
import all QuantumAlg.Core.Execution.State.Support

/-! # Attach an ordered key's modulus to its arbitrary correlated caller input -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open Execution EkeraHastadStyle.Canonical

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable (base : RuntimeCtx .quantum) (N : Nat)

private def modulusValue : CShape.Value (.unsignedWord (arithmeticBits N + 1)) :=
  .unsignedWord ⟨N, by
    have fit := modulus_lt_arithmeticCapacity N
    change N < CShape.wordModulus (arithmeticBits N + 1)
    simp only [CShape.wordModulus, pow_succ]
    omega⟩

private def extendModulus (original : Store base) : Store (borrowedContext base N) :=
  ⟨(modulusValue N, original.cells)⟩

private lemma extendModulus_read (original : Store base) :
    ((extendModulus base N original).read (borrowedModulus base N)).toNat = N := rfl

private def modulusLabel (value : Store base × ClassicalOracleModel.empty.HiddenState) :
    Store (borrowedContext base N) × ClassicalOracleModel.empty.HiddenState :=
  (extendModulus base N value.1, value.2)

/-- A key branch supplies its modulus as caller data and preserves the entire input block. -/
def inputWithModulus {Reference : Register}
    (input : OracleInput .empty base Reference) :
    OracleInput .empty (borrowedContext base N) Reference where
  state := input.state.mapClassical (modulusLabel base N)
  normalized := (input.state.mapClassical_mass (modulusLabel base N)).trans input.normalized

/-- Attaching the borrowed word preserves the full caller-and-reference quantum marginal. -/
lemma inputWithModulus_quantumMarginal {Reference : Register}
    (input : OracleInput .empty base Reference) :
    (inputWithModulus base N input).state.quantumMarginal = input.state.quantumMarginal :=
  input.state.mapClassical_quantumMarginal (modulusLabel base N)

private def originalLabel
    (value : Store (borrowedContext base N) × ClassicalOracleModel.empty.HiddenState) :
    Store base × ClassicalOracleModel.empty.HiddenState :=
  (⟨value.1.cells.2⟩, value.2)

/-- Removing the extra input cell recovers every original classical and reference block. -/
lemma inputWithModulus_originalState {Reference : Register}
    (input : OracleInput .empty base Reference) :
    ((inputWithModulus base N input).state.mapClassical (originalLabel base N)) = input.state := by
  change (input.state.mapClassical (modulusLabel base N)).mapClassical (originalLabel base N) = _
  rw [ExecutionState.executionState_mapClassical_comp]
  have labels : originalLabel base N ∘ modulusLabel base N = id := by
    funext entry
    cases entry
    rfl
  rw [labels, ExecutionState.mapClassical_id]

/-- Every positive block of the adapted input reads exactly the presented modulus. -/
lemma inputWithModulus_admitted {Reference : Register}
    (input : OracleInput .empty base Reference)
    (entry : Store (borrowedContext base N) × ClassicalOracleModel.empty.HiddenState)
    (positive : 0 < ((inputWithModulus base N input).state.block entry).mass) :
    (entry.1.read (borrowedModulus base N)).toNat = N := by
  change 0 < ((input.state.mapClassical (modulusLabel base N)).block entry).mass at positive
  obtain ⟨original, image, _⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff input.state (modulusLabel base N) entry).mp
      positive
  rw [← image]
  exact extendModulus_read base N original.1

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
