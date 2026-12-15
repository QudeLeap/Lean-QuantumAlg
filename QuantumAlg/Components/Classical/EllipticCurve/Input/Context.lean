/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Input.References

/-!
# One borrowed elliptic-curve input record

The context depends only on public field and scalar capacities. Its single
borrowed classical cell contains every supplied field. Both classical and
quantum programs can read the same record without a mathematical witness.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Input

open Execution

namespace Context

/-- The deterministic key of the sole borrowed input record. -/
def key (kind : ProblemKind) : StorageKey :=
  RuntimeCtx.canonicalFreshKey (RuntimeCtx.empty : RuntimeCtx kind)

lemma key_fresh (kind : ProblemKind) :
    key kind ∉ (RuntimeCtx.empty : RuntimeCtx kind).keys :=
  RuntimeCtx.canonicalFreshKey_fresh _

/-- The actual caller input context depends only on its two capacities. -/
def pre (kind : ProblemKind) (width scalarWidth : Nat) : RuntimeCtx kind :=
  RuntimeCtx.empty.addBorrowedInput (key kind) (shape width scalarWidth) (key_fresh kind)

/-- A structural read of the sole borrowed cell. -/
def reference (kind : ProblemKind) (width scalarWidth : Nat) :
    CInputRef (pre kind width scalarWidth) (shape width scalarWidth) :=
  .storage (CStorageRef.borrowedInputHead RuntimeCtx.empty (key kind)
    (shape width scalarWidth) (key_fresh kind))

/-- Populate the existing input cell with arbitrary raw input data. -/
def store (kind : ProblemKind) {width scalarWidth : Nat}
    (input : CShape.Value (shape width scalarWidth)) : Store (pre kind width scalarWidth) :=
  ⟨input, ()⟩

/-- The canonical structural reference reads the supplied record unchanged. -/
lemma store_read (kind : ProblemKind) {width scalarWidth : Nat}
    (input : CShape.Value (shape width scalarWidth)) :
    (store kind input).read (reference kind width scalarWidth) = input := rfl

/-- The entire input encoding remains resident. -/
lemma residentSpace (kind : ProblemKind) (width scalarWidth : Nat) :
    (pre kind width scalarWidth).residentSpace = SpacePool.ofShape (shape width scalarWidth) := by
  simp only [pre, RuntimeCtx.residentSpace_addBorrowedInput,
    RuntimeCtx.residentSpace_empty, add_zero]

/-- The actual borrowed context contains exactly the six fields' total bit count. -/
lemma classicalBits (kind : ProblemKind) (width scalarWidth : Nat) :
    (pre kind width scalarWidth).residentSpace .classicalBits =
      7 * width + scalarWidth + 4 := by
  rw [residentSpace]
  exact shape_bitWidth width scalarWidth

/-- Admitting the classical record supplies no quantum wire. -/
lemma quantumWires (kind : ProblemKind) (width scalarWidth : Nat) :
    (pre kind width scalarWidth).quantumWires = [] := rfl

/-- Borrowed input storage is not additional auxiliary workspace. -/
lemma auxiliarySpace (kind : ProblemKind) (width scalarWidth : Nat) :
    (pre kind width scalarWidth).auxiliarySpace = 0 := by
  simp only [pre, RuntimeCtx.auxiliarySpace_addBorrowedInput, RuntimeCtx.auxiliarySpace_empty]

end Context

end QuantumAlg.ClassicalRoutines.EllipticCurve.Input
