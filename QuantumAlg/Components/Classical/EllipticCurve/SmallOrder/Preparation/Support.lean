/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module
import all QuantumAlg.Core.Execution.State.Positive
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Semantics

/-! # Positive native records of the actual small-order preparation code. -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation.Support
open Execution
noncomputable section
local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

attribute [local implicit_reducible] post code selected blank
  OffsetPoint.Runtime.Preparation.post Prefix.outputShape Prefix.resultCtx Prefix.post

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width capacity : Nat}

lemma code_small_block_mass_pos_iff
    (baseCount : Nat) (witness : Input.Witness width capacity)
    (input : CInputRef ctx (Input.shape width capacity))
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (validInput : ∀ entry, 0 < (state.block entry).mass →
      Input.valid witness (entry.1.read input))
    (small : witness.instanceData.subgroupOrder ≤ cutoff capacity)
    (value : Store (post ctx width capacity baseCount) ×
      (model.HiddenState × (History × (code (model := model) baseCount input).Path))) :
    0 < (((code (model := model) baseCount input).execute
      environment Reference state).block value).mass ↔
      ∃ original : Store ctx × (model.HiddenState × History),
        (let result := smallRecord (model := model) baseCount witness input environment
          (original.1, original.2.1)
         (result.1.1, (result.1.2, (original.2.2, result.2)))) = value ∧
        0 < (state.block original).mass := by
  rw [code_small_execute baseCount witness input environment Reference state validInput small]
  exact Execution.register_cast_mapClassical_positive_iff
    (same := (post_register ctx width capacity baseCount).symm)
    (decision := _) state
    (fun entry =>
      let result := smallRecord (model := model) baseCount witness input environment
        (entry.1, entry.2.1)
      (result.1.1, (result.1.2, (entry.2.2, result.2)))) value

end
end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation.Support
