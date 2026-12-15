/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Measured.FeedForward
import all QuantumAlg.Core.Execution.Measurement.Matrix
import all QuantumAlg.Core.Execution.Selected.Product.FieldCases
import all QuantumAlg.Core.Execution.Selected.Product.FieldCases.Execution
import all QuantumAlg.Core.Execution.Selected.Product.FieldCases.Reference
import all QuantumAlg.Core.Execution.Selected.Product.Tag
import Mathlib.Data.Fintype.Sigma

/-! # Full joint matrix entries of literal raw-input dispatch -/

namespace QuantumAlg.Circuit.ProductFieldCases

open Execution ProductTag
open scoped BigOperators

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

variable {model : ExecutionModel} {pre post : RuntimeCtx model.kind} {allowAllocation : Bool}
  {width : Nat}

/-- Arbitrary local and reference coordinates keep every original complete raw-input fiber. -/
lemma weighted_matrix_fibers (parameter : CInputRef pre (Parameter width))
    (arms : Fin (2 ^ width) → Circuit model pre post allowAllocation)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State pre Reference (model.HiddenState × History))
    (weight : Store post → ℂ) (left right : (post.register.prod Reference).Index) :
    ExecutionState.weightedMatrixEntry ((code parameter arms).execute environment Reference state)
      (fun entry => weight entry.1) left right =
      ∑ raw : (Parameter width).Value,
        ExecutionState.weightedMatrixEntry
          ((arms (wordIndex raw.first)).execute environment Reference
            (state.selectClassical (fun entry => entry.1.read parameter) raw))
          (fun entry => weight entry.1) left right := by
  let original (raw : (Parameter width).Value) :=
    (arms (wordIndex raw.first)).execute environment Reference
      (state.selectClassical (fun entry => entry.1.read parameter) raw)
  let actual := (code parameter arms).execute environment Reference state
  let NativeRecord := Store post × (model.HiddenState × (History × (code parameter arms).Path))
  let RawRecord (raw : (Parameter width).Value) :=
    Store post × (model.HiddenState × (History × (arms (wordIndex raw.first)).Path))
  let encode : (Σ raw, RawRecord raw) ≃ NativeRecord := records parameter arms History
  let term (entry : NativeRecord) := weight entry.1 * (actual.block entry).matrix left right
  calc
    _ = ∑ entry : NativeRecord, term entry := rfl
    _ = ∑ entry : (Σ raw, RawRecord raw), term (encode entry) :=
      (Equiv.sum_comp encode term).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro raw _
      apply Finset.sum_congr rfl
      rintro ⟨store, service, history, child⟩ _
      let decoded : Σ raw : (Parameter width).Value, (arms (wordIndex raw.first)).Path :=
        ⟨raw, child⟩
      change weight store *
        (actual.block (store, service, history, (paths parameter arms).symm decoded)).matrix
          left right =
        weight store * ((original raw).block (store, service, history, child)).matrix left right
      have block := execute_block parameter arms environment Reference state store service
        history ((paths parameter arms).symm decoded)
      dsimp only at block
      rw [Equiv.apply_symm_apply] at block
      exact congrArg (fun density => weight store * density.matrix left right) block

/-- A filter on actual final Stores preserves all entries of each raw-input fiber. -/
lemma store_matrix_fibers (parameter : CInputRef pre (Parameter width))
    (arms : Fin (2 ^ width) → Circuit model pre post allowAllocation)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State pre Reference (model.HiddenState × History)) (predicate : Store post → Prop)
    [DecidablePred predicate] (left right : (post.register.prod Reference).Index) :
    (((code parameter arms).execute environment Reference state).filterClassical
      (fun entry => predicate entry.1)).quantumMarginal.matrix left right =
      ∑ raw : (Parameter width).Value,
        (((arms (wordIndex raw.first)).execute environment Reference
          (state.selectClassical (fun entry => entry.1.read parameter) raw)).filterClassical
          (fun entry => predicate entry.1)).quantumMarginal.matrix left right := by
  rw [ExecutionState.filterClassical_matrix_weighted]
  refine (weighted_matrix_fibers parameter arms environment Reference state
    (fun store => if predicate store then 1 else 0) left right).trans ?_
  apply Finset.sum_congr rfl
  intro raw _
  let reached := (arms (wordIndex raw.first)).execute environment Reference
    (state.selectClassical (fun entry => entry.1.read parameter) raw)
  exact (ExecutionState.filterClassical_matrix_weighted reached
    (fun entry => predicate entry.1) left right).symm

end

end QuantumAlg.Circuit.ProductFieldCases
