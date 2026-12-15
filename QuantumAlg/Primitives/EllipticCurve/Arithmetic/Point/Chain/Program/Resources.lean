/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Program
import Lean.Elab.Tactic.Omega

/-! # Same-path accounting for the original point arithmetic chronology -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Chain.Program

open Execution

/-- An independent natural-number ceiling for each actual child occurrence. -/
structure ChildBounds where
  seed : Nat
  unseed : Nat
  query : Fin 6 → Nat
  enable : Nat
  clearEnable : Nat
  division : Nat
  multiplication : Nat
  subtractSquare : Nat
  normal : Nat
  clearNormal : Nat
  reflect : Nat

namespace Children

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind} {alloc : Bool}
  (charge : (code : Circuit model ctx ctx alloc) → code.Path → Nat)

private def PathBound (code : Circuit model ctx ctx alloc) (limit : Nat) : Prop :=
  ∀ path, charge code path ≤ limit

private lemma seq_pathBound
    (additive : ∀ first second (path : (Circuit.seq first second).Path),
      charge (first.seq second) path = charge first path.1 + charge second path.2)
    {left right : Circuit model ctx ctx alloc} {first second : Nat}
    (leftBound : PathBound charge left first) (rightBound : PathBound charge right second) :
    PathBound charge (left.seq right) (first + second) := by
  intro path
  rw [additive]
  exact Nat.add_le_add (leftBound path.1) (rightBound path.2)

/-- Gate, time and classical ledgers follow the same six queries and two arithmetic calls. -/
lemma circuit_pathBound
    (additive : ∀ first second (path : (Circuit.seq first second).Path),
      charge (first.seq second) path = charge first path.1 + charge second path.2)
    (children : Children model ctx alloc) (limit : ChildBounds)
    (seed : PathBound charge children.seed limit.seed)
    (unseed : PathBound charge children.unseed limit.unseed)
    (query : ∀ index, PathBound charge (children.query index) (limit.query index))
    (enable : PathBound charge children.enable limit.enable)
    (clearEnable : PathBound charge children.clearEnable limit.clearEnable)
    (division : PathBound charge children.division limit.division)
    (multiplication : PathBound charge children.multiplication limit.multiplication)
    (subtractSquare : PathBound charge children.subtractSquare limit.subtractSquare)
    (normal : PathBound charge children.normal limit.normal)
    (clearNormal : PathBound charge children.clearNormal limit.clearNormal)
    (reflect : PathBound charge children.reflect limit.reflect)
    (path : children.circuit.Path) :
    charge children.circuit path ≤
      limit.seed + limit.unseed + limit.query 0 + limit.query 1 + limit.query 2 +
        limit.query 3 + limit.query 4 + limit.query 5 + 3 * limit.enable +
        3 * limit.clearEnable + limit.division + limit.multiplication + limit.subtractSquare +
        limit.normal + limit.clearNormal + limit.reflect := by
  have differences := seq_pathBound charge additive seed
    (seq_pathBound charge additive (query 0) (query 1))
  have divide := seq_pathBound charge additive enable
    (seq_pathBound charge additive division clearEnable)
  have multiply := seq_pathBound charge additive (query 2)
    (seq_pathBound charge additive enable
      (seq_pathBound charge additive subtractSquare
        (seq_pathBound charge additive normal
          (seq_pathBound charge additive multiplication clearEnable))))
  have reflection := seq_pathBound charge additive (query 3)
    (seq_pathBound charge additive enable
      (seq_pathBound charge additive clearNormal
        (seq_pathBound charge additive reflect clearEnable)))
  have finish := seq_pathBound charge additive (query 4)
    (seq_pathBound charge additive (query 5) unseed)
  have exactPath := seq_pathBound charge additive differences
    (seq_pathBound charge additive divide
      (seq_pathBound charge additive multiply (seq_pathBound charge additive reflection finish)))
  have bound := exactPath path
  change charge children.circuit path ≤ _ at bound
  omega

private def PathCharge (code : Circuit model ctx ctx alloc) (amount : Nat) : Prop :=
  ∀ path, charge code path = amount

private lemma seq_pathCharge
    (additive : ∀ first second (path : (Circuit.seq first second).Path),
      charge (first.seq second) path = charge first path.1 + charge second path.2)
    {left right : Circuit model ctx ctx alloc} {first second : Nat}
    (leftCharge : PathCharge charge left first) (rightCharge : PathCharge charge right second) :
    PathCharge charge (left.seq right) (first + second) := by
  intro path
  exact (additive left right path).trans
    (congrArg₂ Nat.add (leftCharge path.1) (rightCharge path.2))

/-- Exact child charges sum over the same six query occurrences and both arithmetic calls. -/
lemma circuit_pathCharge
    (additive : ∀ first second (path : (Circuit.seq first second).Path),
      charge (first.seq second) path = charge first path.1 + charge second path.2)
    (children : Children model ctx alloc) (amount : ChildBounds)
    (seed : ∀ path, charge children.seed path = amount.seed)
    (unseed : ∀ path, charge children.unseed path = amount.unseed)
    (query : ∀ index path, charge (children.query index) path = amount.query index)
    (enable : ∀ path, charge children.enable path = amount.enable)
    (clearEnable : ∀ path, charge children.clearEnable path = amount.clearEnable)
    (division : ∀ path, charge children.division path = amount.division)
    (multiplication : ∀ path, charge children.multiplication path = amount.multiplication)
    (subtractSquare : ∀ path, charge children.subtractSquare path = amount.subtractSquare)
    (normal : ∀ path, charge children.normal path = amount.normal)
    (clearNormal : ∀ path, charge children.clearNormal path = amount.clearNormal)
    (reflect : ∀ path, charge children.reflect path = amount.reflect)
    (path : children.circuit.Path) :
    charge children.circuit path =
      amount.seed + amount.unseed + amount.query 0 + amount.query 1 + amount.query 2 +
        amount.query 3 + amount.query 4 + amount.query 5 + 3 * amount.enable +
        3 * amount.clearEnable + amount.division + amount.multiplication + amount.subtractSquare +
        amount.normal + amount.clearNormal + amount.reflect := by
  have differences := seq_pathCharge charge additive seed
    (seq_pathCharge charge additive (query 0) (query 1))
  have divide := seq_pathCharge charge additive enable
    (seq_pathCharge charge additive division clearEnable)
  have multiply := seq_pathCharge charge additive (query 2)
    (seq_pathCharge charge additive enable
      (seq_pathCharge charge additive subtractSquare
        (seq_pathCharge charge additive normal
          (seq_pathCharge charge additive multiplication clearEnable))))
  have reflection := seq_pathCharge charge additive (query 3)
    (seq_pathCharge charge additive enable
      (seq_pathCharge charge additive clearNormal
        (seq_pathCharge charge additive reflect clearEnable)))
  have finish := seq_pathCharge charge additive (query 4)
    (seq_pathCharge charge additive (query 5) unseed)
  have exactPath := seq_pathCharge charge additive differences
    (seq_pathCharge charge additive divide
      (seq_pathCharge charge additive multiply (seq_pathCharge charge additive reflection finish)))
  have counted := exactPath path
  change charge children.circuit path = _ at counted
  omega

end Children

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Chain.Program
