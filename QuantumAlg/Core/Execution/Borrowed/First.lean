/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Borrowed.Support
import all QuantumAlg.Core.Execution.Circuit.Restoration
import all QuantumAlg.Core.Execution.Classical.Retained.Cells
import all QuantumAlg.Core.Execution.Measurement.Cells.Inputs
import all QuantumAlg.Core.Execution.Owned.ClassicalInputs

/-!
# Admission of the first borrowed classical input

Track the original storage role and its first projection in the borrowed
classical state. Complete borrowed restoration then transports any supported
input predicate across the circuit, including the caller's reference and history.
-/

namespace QuantumAlg.Execution

noncomputable section

private def ReadsBorrowed {kind : ProblemKind} {ctx : RuntimeCtx kind} {shape : CShape}
    (input : CInputRef ctx shape) : Prop :=
  ∃ ref : CStorageRef ctx shape, input = .storage ref ∧ ref.role = .borrowedInput

private lemma readsBorrowed_retain {ctx : RuntimeCtx .quantum} {shape : CShape}
    {input : CInputRef ctx shape} (borrowed : ReadsBorrowed input) (key : StorageKey)
    (added : CShape) (fresh : key ∉ ctx.keys) :
    ReadsBorrowed (input.underRetained key added fresh) := by
  obtain ⟨ref, rfl, role⟩ := borrowed
  exact ⟨ref.underRetained key added fresh, rfl, role⟩

private def FirstBorrowedRead {kind : ProblemKind} {ctx : RuntimeCtx kind} {shape : CShape}
    (tail : CShape) (input : CInputRef ctx shape) : Prop :=
  ReadsBorrowed input ∧
    ∃ equal : ctx.borrowedClassicalShape = .product shape tail,
      ∀ store : Store ctx,
        (Equiv.cast (congrArg CShape.Value equal) store.readBorrowedClassical).first =
          store.read input

private lemma firstBorrowed_retain {ctx : RuntimeCtx .quantum} {shape tail : CShape}
    {input : CInputRef ctx shape} (first : FirstBorrowedRead tail input)
    (key : StorageKey) (added : CShape) (fresh : key ∉ ctx.keys) :
    FirstBorrowedRead tail (input.underRetained key added fresh) := by
  obtain ⟨borrowed, equal, selected⟩ := first
  refine ⟨readsBorrowed_retain borrowed key added fresh, equal, ?_⟩
  intro store
  let previous : Store ctx := ⟨store.cells.2⟩
  obtain ⟨ref, rfl, _⟩ := borrowed
  exact selected previous

private lemma firstBorrowed_retainedCells {ctx : RuntimeCtx .quantum} {shape tail : CShape}
    (shapes : List CShape) {input : CInputRef ctx shape} (first : FirstBorrowedRead tail input) :
    FirstBorrowedRead tail ((RetainedCells.transport ctx shapes).liftInput input) := by
  obtain ⟨ref, rfl, _⟩ := first.1
  induction shapes with
  | nil => exact first
  | cons head rest ih =>
      exact firstBorrowed_retain ih (RetainedCells.context ctx rest).canonicalFreshKey head
        (RetainedCells.context ctx rest).canonicalFreshKey_fresh

private lemma firstBorrowed_ownedLayout {ctx : RuntimeCtx .quantum} {shape tail : CShape}
    {input : CInputRef ctx shape} (first : FirstBorrowedRead tail input)
    (key : StorageKey) {systemCount : Nat} (layout : QuantumLayout systemCount)
    (fresh : key ∉ ctx.keys) (disjoint : List.Disjoint layout.identities ctx.physicalIdx) :
    FirstBorrowedRead tail (input.underOwnedLayout key layout fresh disjoint) := by
  obtain ⟨⟨ref, rfl, role⟩, equal, selected⟩ := first
  refine ⟨⟨ref.underOwnedLayout key layout fresh disjoint, rfl, role⟩, equal, ?_⟩
  intro store
  exact selected ⟨store.cells.2⟩

private lemma firstBorrowed_measurements {ctx : RuntimeCtx .quantum} {shape tail : CShape}
    {input : CInputRef ctx shape} (first : FirstBorrowedRead tail input) (count : Nat) :
    FirstBorrowedRead tail (MeasurementCells.liftInput 2 input count) := by
  induction count with
  | zero => exact first
  | succ count ih => exact firstBorrowed_retain ih _ _ _

private lemma firstBorrowed_admitted_of_execution {model : ExecutionModel}
    {pre post : RuntimeCtx model.kind} (code : Circuit model pre post)
    (environment : model.Environment) (noBorrowed : pre.borrowedQuantumWires = [])
    {shape tail : CShape} {earlier : CInputRef pre shape} {later : CInputRef post shape}
    (earlierFirst : FirstBorrowedRead tail earlier) (laterFirst : FirstBorrowedRead tail later)
    (valid : shape.Value → Prop)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State pre Reference (model.HiddenState × History))
    (supported : ∀ entry, 0 < (state.block entry).mass → valid (entry.1.read earlier)) :
    ∀ entry, 0 < ((code.execute environment Reference state).block entry).mass →
      valid (entry.1.read later) := by
  obtain ⟨_, firstShape, firstRead⟩ := earlierFirst
  obtain ⟨_, lastShape, lastRead⟩ := laterFirst
  have kept := code.borrowedRestored_of_noBorrowedQuantum environment noBorrowed Reference state
  intro entry positive
  obtain ⟨original, originalPositive, equal⟩ := code.borrowedRestored_supported_initial
    Reference state (code.execute environment Reference state) kept entry positive
  have same := congrArg
    (fun value : pre.borrowedClassicalShape.Value =>
      (Equiv.cast (congrArg CShape.Value firstShape) value).first) equal
  have transport (value : post.borrowedClassicalShape.Value) :
      Equiv.cast (congrArg CShape.Value firstShape) (code.borrowedClassicalValueTransport value) =
        Equiv.cast (congrArg CShape.Value lastShape) value := by
    simp only [Circuit.borrowedClassicalValueTransport, Equiv.cast_apply, cast_cast]
  rw [transport, firstRead original.1, lastRead entry.1] at same
  exact same ▸ supported original originalPositive

end

end QuantumAlg.Execution
