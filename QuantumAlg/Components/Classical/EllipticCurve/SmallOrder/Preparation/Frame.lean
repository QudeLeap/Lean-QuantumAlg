/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Allocation
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Prefix.Semantics

/-!
# Original inputs and the paid decision of the same prefix record

These laws use the existing prefix's chosen full execution record. The real
scan can change only its fresh optional result, and the paid cutoff only its
fresh flag. The actual false flag implies the large-order premise needed by
table mathematics; callers do not supply that premise to the runtime program.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation

open Execution

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

attribute [local implicit_reducible] Prefix.outputShape Prefix.resultCtx Prefix.post

variable {model : ExecutionModel} [BitWord.Selected model]
  {environment : model.Environment} {ctx : RuntimeCtx model.kind} {width capacity : Nat}

omit [BitWord.Selected model] in
private lemma result_not_mem_input {shape : CShape} (observed : CInputRef ctx shape) :
    (Prefix.resultRef ctx capacity).key ∉ (Prefix.liftInput capacity observed).storageKeys := by
  dsimp only [Prefix.liftInput]
  rw [CInputRef.storageKeys_underRetained]
  exact CInputRef.fresh_not_mem_storageKeys_underRetained observed ctx.canonicalFreshKey
    (Prefix.outputShape capacity) ctx.canonicalFreshKey_fresh

/-- The same chosen prefix record preserves every original structural input on valid input. -/
lemma prefix_record_read (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (before : Store ctx × model.HiddenState)
    (validInput : EllipticCurve.Input.valid witness (before.1.read input))
    {shape : CShape} (observed : CInputRef ctx shape) :
    (Prefix.record (environment := environment) witness input before).1.1.read
      (Prefix.liftInput capacity observed) = before.1.read observed := by
  by_cases small : (before.1.read (EllipticCurve.Input.orderRef input)).toNat ≤ cutoff capacity
  · obtain ⟨scalar, _, _, _, actual⟩ :=
      Prefix.record_small (environment := environment) witness input before validInput small
    rw [actual, Store.read_write_of_not_mem_storageKeys _ _ _ _
      (result_not_mem_input observed), Prefix.write_flag_read, Prefix.preparedStore_read]
  · rw [(Prefix.record_large (environment := environment) witness input before small).1,
      Prefix.write_flag_read, Prefix.preparedStore_read]

/-- The actual retained flag agrees exactly with the original paid cutoff predicate. -/
lemma prefix_record_flag (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (before : Store ctx × model.HiddenState)
    (validInput : EllipticCurve.Input.valid witness (before.1.read input)) :
    (Prefix.record (environment := environment) witness input before).1.1.read
      (Cutoff.flagRead (Prefix.flagRef ctx capacity)) =
        .bit (decide ((before.1.read (EllipticCurve.Input.orderRef input)).toNat ≤
          cutoff capacity)) := by
  by_cases small : (before.1.read (EllipticCurve.Input.orderRef input)).toNat ≤ cutoff capacity
  · obtain ⟨scalar, _, _, _, actual⟩ :=
      Prefix.record_small (environment := environment) witness input before validInput small
    rw [actual, Prefix.write_result_flag]
    simp only [small, decide_true]
    exact Store.read_write_same _ (Prefix.flagRef ctx capacity) (.bit true)
  · rw [(Prefix.record_large (environment := environment) witness input before small).2.2]
    simp only [small, decide_false]

omit [BitWord.Selected model] in
/-- A rejected actual cutoff establishes the required point-order range from raw input. -/
lemma large_of_rejected (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (before : Store ctx × model.HiddenState)
    (validInput : EllipticCurve.Input.valid witness (before.1.read input))
    (rejected : ¬ (before.1.read (EllipticCurve.Input.orderRef input)).toNat ≤ cutoff capacity) :
    3 < witness.instanceData.subgroupOrder := by
  have order : (before.1.read (EllipticCurve.Input.orderRef input)).toNat =
      witness.instanceData.subgroupOrder := EllipticCurve.Input.valid_order witness validInput
  rw [order] at rejected
  unfold cutoff SuccessParameters.subgroupCutoff SuccessParameters.shiftedWidth at rejected
  omega

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation
