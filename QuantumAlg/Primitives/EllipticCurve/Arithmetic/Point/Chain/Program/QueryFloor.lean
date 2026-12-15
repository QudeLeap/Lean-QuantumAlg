/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Chain.Program
import Lean.Elab.Tactic.Omega

/-! # Minimum charge from every actual query in the point sequence -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
namespace Point.Chain.Program.Children

open Execution

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind} {alloc : Bool}
  (charge : (code : Circuit model ctx ctx alloc) → code.Path → Nat)

private def PathFloor (code : Circuit model ctx ctx alloc) (minimum : Nat) : Prop :=
  ∀ path, minimum ≤ charge code path

private lemma seq_pathFloor
    (additive : ∀ first second (path : (first.seq second).Path),
      charge (first.seq second) path = charge first path.1 + charge second path.2)
    {left right : Circuit model ctx ctx alloc} {first second : Nat}
    (leftFloor : PathFloor charge left first) (rightFloor : PathFloor charge right second) :
    PathFloor charge (left.seq right) (first + second) := by
  intro path
  rw [additive]
  exact Nat.add_le_add (leftFloor path.1) (rightFloor path.2)

/-- Each of the six fixed query occurrences contributes its minimum on the original path. -/
lemma circuit_queryFloor_le
    (additive : ∀ first second (path : (first.seq second).Path),
      charge (first.seq second) path = charge first path.1 + charge second path.2)
    (children : Children model ctx alloc) (minimum : Nat)
    (query : ∀ index, PathFloor charge (children.query index) minimum)
    (path : children.circuit.Path) :
    6 * minimum ≤ charge children.circuit path := by
  have zero (code : Circuit model ctx ctx alloc) : PathFloor charge code 0 :=
    fun _ => Nat.zero_le _
  have differences := seq_pathFloor charge additive (zero children.seed)
    (seq_pathFloor charge additive (query 0) (query 1))
  have divide := zero children.divide
  have multiply := seq_pathFloor charge additive (query 2)
    (zero (children.enable.seq (children.subtractSquare.seq
      (children.normal.seq (children.multiplication.seq children.clearEnable)))))
  have reflection := seq_pathFloor charge additive (query 3)
    (zero (children.enable.seq (children.clearNormal.seq
      (children.reflect.seq children.clearEnable))))
  have finish := seq_pathFloor charge additive (query 4)
    (seq_pathFloor charge additive (query 5) (zero children.unseed))
  have full := seq_pathFloor charge additive differences
    (seq_pathFloor charge additive divide (seq_pathFloor charge additive multiply
      (seq_pathFloor charge additive reflection finish)))
  have bound := full path
  change _ ≤ charge children.circuit path at bound
  omega

end Point.Chain.Program.Children
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
