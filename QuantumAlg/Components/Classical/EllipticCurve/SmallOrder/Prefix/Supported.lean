/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Prefix.Semantics
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Prefix.Resources
import all QuantumAlg.Core.Algorithm.ExecutionState.Map

/-! # The large-order prefix never runs the scan on a supported record -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Prefix

open Execution

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {width capacity : Nat} (environment : model.Environment)
  (witness : EllipticCurve.Input.Witness width capacity)
  (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))

private lemma record_idle (before : Store ctx × model.HiddenState)
    (large : cutoff capacity < (before.1.read (EllipticCurve.Input.orderRef input)).toNat) :
    (record (environment := environment) witness input before).2.2.2 = Sum.inr () := by
  let supplied := liftInput capacity input
  let flag := flagRef ctx capacity
  let after := (Cutoff.step (environment := environment)
    (EllipticCurve.Input.orderRef supplied) flag (preparedStore capacity before.1)).1
  have rejected : ¬ ((preparedStore capacity before.1).read
      (EllipticCurve.Input.orderRef supplied)).toNat ≤ scanBound capacity := by
    rw [prepared_order]
    exact fun small => large.not_ge (small.trans (Nat.min_le_left _ _))
  have choice : (after.read (Cutoff.flagRead flag)).toBool = false := by
    dsimp only [after]
    rw [Cutoff.step_store]
    simp only [rejected, decide_false, Cutoff.flagRead, Store.read_write_same]
    rfl
  change (Circuit.conditionalClassicalStep _ _ _ _
    (after.read (Cutoff.flagRead flag)).toBool (after, before.2)).2 = _
  rw [choice]
  rfl

/-- The retained cells have no events. Only the charged cutoff remains on this branch. -/
lemma large_record_pool_le (before : Store ctx × model.HiddenState)
    (large : cutoff capacity < (before.1.read (EllipticCurve.Input.orderRef input)).toNat) :
    (code (model := model) input).resourcePool
      (record (environment := environment) witness input before).2 ≤
        Cutoff.envelope model capacity := by
  let path := (record (environment := environment) witness input before).2
  let supplied := liftInput capacity input
  let flag := flagRef ctx capacity
  let test := Cutoff.into (model := model) (EllipticCurve.Input.orderRef supplied) flag
  let branch := selected (model := model) supplied flag (resultRef ctx capacity)
  have idle : path.2.2 = Sum.inr () := record_idle environment witness input before large
  change ResourcePool.ofList (test.eventTrace path.2.1 ++ branch.eventTrace path.2.2) ≤ _
  rw [idle, show branch.eventTrace (Sum.inr ()) = [] from rfl, List.append_nil]
  exact Cutoff.into_pool_le _ flag path.2.1

include witness in
/-- Each positive output block has an actual positive predecessor and its recorded path. -/
lemma large_supported_pool_le {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (large : ∀ entry, 0 < (state.block entry).mass →
      cutoff capacity < (entry.1.read (EllipticCurve.Input.orderRef input)).toNat)
    (result : Store (post ctx capacity) × (model.HiddenState ×
      (History × (code (model := model) input).Path)))
    (positive : 0 < (((code (model := model) input).execute environment Reference state).block
      result).mass) :
    (code (model := model) input).resourcePool result.2.2.2 ≤ Cutoff.envelope model capacity := by
  rw [code_execute witness input] at positive
  let update := fun entry : Store ctx × (model.HiddenState × History) =>
    let recPath := record (environment := environment) witness input (entry.1, entry.2.1)
    (recPath.1.1, (recPath.1.2, (entry.2.2, recPath.2)))
  obtain ⟨source, rfl, active⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff state update result).mp positive
  exact large_record_pool_le environment witness input (source.1, source.2.1) (large source active)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Prefix
