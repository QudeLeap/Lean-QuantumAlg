/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Composition.Range.Record

/-! # Additive charges of a fixed body repeated over the actual finite sequence -/

namespace QuantumAlg.Circuit

open Execution

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind} {alloc : Bool}

/-- Sum the independent per-path bound of every executed iteration. -/
lemma forRange_charge_le (body : Circuit model ctx ctx alloc)
    (charge : (code : Circuit model ctx ctx alloc) → code.Path → Nat) (limit : Nat)
    (empty : ∀ selected, charge (.id ctx) selected = 0)
    (serial : ∀ first second (selected : (first.seq second).Path),
      charge (first.seq second) selected = charge first selected.1 + charge second selected.2)
    (bounded : ∀ selected, charge body selected ≤ limit)
    (count : Nat) (path : (Circuit.forRange count fun _ => body).Path) :
    charge (Circuit.forRange count fun _ => body) path ≤ count * limit := by
  induction count with
  | zero =>
      rw [Nat.zero_mul]
      change charge (.id ctx) path ≤ 0
      exact (empty path).le
  | succ count ih =>
    have sum := serial body (forRange count fun _ => body) path
    have allowance := Nat.add_le_add (bounded path.1) (ih path.2)
    exact sum.le.trans (allowance.trans_eq ((Nat.succ_mul count limit).trans
      (Nat.add_comm (count * limit) limit)).symm)

end QuantumAlg.Circuit
