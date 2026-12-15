/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Selected.Product.FieldCases
import all QuantumAlg.Core.Execution.Selected.Product.FieldCases.Execution
import all QuantumAlg.Core.Execution.Selected.Product.Tag
import all QuantumAlg.Core.Execution.Measurement.Fibers
import Mathlib.Data.Fintype.Sigma

/-! # The original raw-input sum of complete weighted reference entries -/

namespace QuantumAlg.Circuit.ProductFieldCases

open Execution ProductTag
open scoped BigOperators

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

private def gatherPaths {Raw Store Hidden History : Type} (Child : Raw → Type) :
    (Σ raw : Raw, Store × (Hidden × (History × Child raw))) ≃
      Store × (Hidden × (History × (Σ raw : Raw, Child raw))) where
  toFun
    | ⟨raw, store, service, history, child⟩ => (store, service, history, ⟨raw, child⟩)
  invFun
    | (store, service, history, ⟨raw, child⟩) => ⟨raw, store, service, history, child⟩
  left_inv := by rintro ⟨raw, store, service, history, child⟩; rfl
  right_inv := by rintro ⟨store, service, history, ⟨raw, child⟩⟩; rfl

variable {model : ExecutionModel} {pre post : RuntimeCtx model.kind} {allowAllocation : Bool}
  {width : Nat}

private def records (parameter : CInputRef pre (Parameter width))
    (arms : Fin (2 ^ width) → Circuit model pre post allowAllocation) (History : Type) :
    (Σ raw : (Parameter width).Value,
      Store post × (model.HiddenState × (History × (arms (wordIndex raw.first)).Path))) ≃
      Store post × (model.HiddenState × (History × (code parameter arms).Path)) :=
  (gatherPaths (Store := Store post) (Hidden := model.HiddenState) (History := History)
    (fun raw : (Parameter width).Value => (arms (wordIndex raw.first)).Path)).trans
    ((Equiv.refl (Store post)).prodCongr ((Equiv.refl model.HiddenState).prodCongr
      ((Equiv.refl History).prodCongr (paths parameter arms).symm)))

/-- Each original raw-input fiber contributes exactly its actual executed reference entry. -/
lemma reference_fibers (parameter : CInputRef pre (Parameter width))
    (arms : Fin (2 ^ width) → Circuit model pre post allowAllocation)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State pre Reference (model.HiddenState × History))
    (weight : Store post → post.register.Index → ℂ) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((code parameter arms).execute environment Reference state)
      (fun entry basis => weight entry.1 basis) left right =
      ∑ raw : (Parameter width).Value,
        ExecutionState.referenceFiberSum
          ((arms (wordIndex raw.first)).execute environment Reference
            (state.selectClassical (fun entry => entry.1.read parameter) raw))
          (fun entry basis => weight entry.1 basis) left right := by
  let original (raw : (Parameter width).Value) :=
    (arms (wordIndex raw.first)).execute environment Reference
      (state.selectClassical (fun entry => entry.1.read parameter) raw)
  let actual := (code parameter arms).execute environment Reference state
  let NativeRecord := Store post × (model.HiddenState × (History × (code parameter arms).Path))
  let RawRecord (raw : (Parameter width).Value) :=
    Store post × (model.HiddenState × (History × (arms (wordIndex raw.first)).Path))
  let encoding : (Σ raw, RawRecord raw) ≃ NativeRecord := records parameter arms History
  let nativeTerm (basis : post.register.Index) (entry : NativeRecord) :=
    weight entry.1 basis * (actual.block entry).matrix (basis, left) (basis, right)
  let originalTerm (basis : post.register.Index)
      (raw : (Parameter width).Value) (entry : RawRecord raw) :=
    weight entry.1 basis * ((original raw).block entry).matrix (basis, left) (basis, right)
  have reindex (basis : post.register.Index) :
      (∑ entry : NativeRecord, nativeTerm basis entry) =
        ∑ raw : (Parameter width).Value, ∑ entry : RawRecord raw, originalTerm basis raw entry := by
    calc
      _ = ∑ entry : (Σ raw, RawRecord raw), nativeTerm basis (encoding entry) :=
        (Equiv.sum_comp encoding (nativeTerm basis)).symm
      _ = _ := by
        rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro raw _
        apply Finset.sum_congr rfl
        rintro ⟨store, service, history, child⟩ _
        let decoded : Σ raw : (Parameter width).Value, (arms (wordIndex raw.first)).Path :=
          ⟨raw, child⟩
        let actualPath := (paths parameter arms).symm decoded
        change weight store basis *
          (actual.block (store, service, history, actualPath)).matrix (basis, left) (basis, right) =
          weight store basis *
            ((original raw).block (store, service, history, child)).matrix (basis, left)
              (basis, right)
        have block := execute_block parameter arms environment Reference state store service
          history ((paths parameter arms).symm decoded)
        dsimp only at block
        rw [Equiv.apply_symm_apply] at block
        exact congrArg (fun density => weight store basis *
          density.matrix (basis, left) (basis, right)) block
  unfold ExecutionState.referenceFiberSum
  exact (Finset.sum_congr rfl (fun basis _ => reindex basis)).trans Finset.sum_comm

end

end QuantumAlg.Circuit.ProductFieldCases
