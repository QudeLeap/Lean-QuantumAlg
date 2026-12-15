/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Core.Execution.Trace
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Tuple.Basic

/-! # A finite circuit tree for a stored word -/

namespace QuantumAlg.Circuit.WordTree

open Execution

noncomputable section

variable {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
  {allowAllocation : Bool}

/-- One branch label for each possible assignment of the stored bits. -/
def Label : Nat → Type
  | 0 => Unit
  | width + 1 => Bool × Label width

/-- List the label bits in the same order in which the input references are read. -/
def labelEquiv : (width : Nat) → Label width ≃ (Fin width → Bool)
  | 0 =>
    { toFun := fun _ => Fin.elim0
      invFun := fun _ => ()
      left_inv := fun label => by cases label; rfl
      right_inv := fun assignment => funext fun index => Fin.elim0 index }
  | width + 1 =>
    ((Equiv.refl Bool).prodCongr (labelEquiv width)).trans
      (Fin.consEquiv (fun _ : Fin (width + 1) => Bool))

/-- Read the branch label without modifying the actual input Store. -/
def readLabel : (width : Nat) → (Fin width → CInputRef pre .bit) → Store pre → Label width
  | 0, _, _ => ()
  | width + 1, inputs, store =>
    ((store.read (inputs 0)).toBool, readLabel width (fun index => inputs index.succ) store)

lemma labelEquiv_read (width : Nat) (inputs : Fin width → CInputRef pre .bit)
    (store : Store pre) :
    labelEquiv width (readLabel width inputs store) =
      fun index => (store.read (inputs index)).toBool := by
  induction width with
  | zero =>
    funext index
    exact Fin.elim0 index
  | succ width ih =>
    funext index
    refine Fin.cases ?_ (fun tail => ?_) index
    · rfl
    · change labelEquiv width (readLabel width (fun i => inputs i.succ) store) tail = _
      exact congrFun (ih (fun i => inputs i.succ)) tail

/-- Instantiate every arm as a concrete child of the binary control tree. -/
def code : (width : Nat) → (Fin width → CInputRef pre .bit) →
    (Label width → Circuit model pre post allowAllocation) →
      Circuit model pre post allowAllocation
  | 0, _, arms => arms ()
  | width + 1, inputs, arms =>
    .ifBit (inputs 0)
      (code width (fun index => inputs index.succ) (fun tail => arms (true, tail)))
      (code width (fun index => inputs index.succ) (fun tail => arms (false, tail)))

private def joinPaths {A : Type} (Child : Bool × A → Type) :
    ((Σ tail : A, Child (true, tail)) ⊕ (Σ tail : A, Child (false, tail))) ≃
      (Σ label : Bool × A, Child label) where
  toFun
    | .inl ⟨tail, path⟩ => ⟨(true, tail), path⟩
    | .inr ⟨tail, path⟩ => ⟨(false, tail), path⟩
  invFun
    | ⟨(true, tail), path⟩ => .inl ⟨tail, path⟩
    | ⟨(false, tail), path⟩ => .inr ⟨tail, path⟩
  left_inv := by rintro (⟨tail, path⟩ | ⟨tail, path⟩) <;> rfl
  right_inv := by rintro ⟨⟨head, tail⟩, path⟩; cases head <;> rfl

/-- Decoding a tree path preserves the entire dependent path of its selected child. -/
def paths : (width : Nat) → (inputs : Fin width → CInputRef pre .bit) →
    (arms : Label width → Circuit model pre post allowAllocation) →
      (code width inputs arms).Path ≃ (Σ label : Label width, (arms label).Path)
  | 0, _, _ =>
    { toFun := fun path => ⟨(), path⟩
      invFun := fun ⟨(), path⟩ => path
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨⟨⟩, path⟩; rfl }
  | width + 1, inputs, arms =>
    (Equiv.sumCongr
      (paths width (fun index => inputs index.succ) (fun tail => arms (true, tail)))
      (paths width (fun index => inputs index.succ) (fun tail => arms (false, tail)))).trans
        (joinPaths fun label => (arms label).Path)

/-- The exact events, live contexts and depth expression come from the decoded child. -/
lemma path_accounting (width : Nat) (inputs : Fin width → CInputRef pre .bit)
    (arms : Label width → Circuit model pre post allowAllocation)
    (path : (code width inputs arms).Path) :
    let selected := paths width inputs arms path
    (code width inputs arms).eventTrace path = (arms selected.1).eventTrace selected.2 ∧
      (code width inputs arms).visitedContexts path =
        (arms selected.1).visitedContexts selected.2 ∧
      (code width inputs arms).eventDepth path = (arms selected.1).eventDepth selected.2 := by
  induction width with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ width ih =>
    rcases path with path | path
    · exact ih (fun index => inputs index.succ) (fun tail => arms (true, tail)) path
    · exact ih (fun index => inputs index.succ) (fun tail => arms (false, tail)) path

/-- Literal constructor count over each leaf of the complete finite table. -/
def armSize : (width : Nat) → (Label width → Circuit model pre post allowAllocation) → Nat
  | 0, arms => (arms ()).size
  | width + 1, arms =>
    armSize width (fun tail => arms (true, tail)) + armSize width (fun tail => arms (false, tail))

lemma code_size (width : Nat) (inputs : Fin width → CInputRef pre .bit)
    (arms : Label width → Circuit model pre post allowAllocation) :
    (code width inputs arms).size = 2 ^ width - 1 + armSize width arms := by
  induction width with
  | zero => simp only [code, armSize, pow_zero, Nat.sub_self, Nat.zero_add]
  | succ width ih =>
    let tail : Fin width → CInputRef pre .bit := fun index => inputs index.succ
    let yes : Label width → Circuit model pre post allowAllocation :=
      fun label => arms (true, label)
    let no : Label width → Circuit model pre post allowAllocation :=
      fun label => arms (false, label)
    change 1 + (code width tail yes).size + (code width tail no).size =
      2 ^ (width + 1) - 1 + (armSize width yes + armSize width no)
    rw [ih tail yes, ih tail no, pow_succ]
    have positive : 0 < (2 : Nat) ^ width := pow_pos (by decide) _
    omega

end

end QuantumAlg.Circuit.WordTree
