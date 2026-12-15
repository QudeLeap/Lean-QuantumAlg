/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Classical.Composition.Range.Record
public import QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Record
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import Mathlib.Algebra.BigOperators.Fin

/-!
# Static size of expanded finite ranges

Every indexed child is stored, along with one sequencing node per child and
the final identity. A uniform child bound therefore multiplies the count.
This differs from `iterate`, which stores only one reusable body.
-/

namespace QuantumAlg.Circuit

open scoped BigOperators

noncomputable section

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind} {allowAllocation : Bool}

/-- The exact stored range includes every body and all sequencing and terminal nodes. -/
public lemma forRange_size (count : Nat)
    (body : Fin count → Circuit model ctx ctx allowAllocation) :
    (forRange count body).size = count + 1 + ∑ index, (body index).size := by
  induction count with
  | zero => simp only [forRange, circuit_id_size, Finset.univ_eq_empty,
      Finset.sum_empty, Nat.zero_add, Nat.add_zero]
  | succ count ih =>
      rw [forRange, circuit_seq_size, ih, Fin.sum_univ_succ]
      omega

/-- One independent per-child allowance charges all stored bodies, including a zero-length range. -/
public lemma forRange_size_le (count bound : Nat)
    (body : Fin count → Circuit model ctx ctx allowAllocation)
    (bounded : ∀ index, (body index).size ≤ bound) :
    (forRange count body).size ≤ 1 + count * (bound + 1) := by
  rw [forRange_size]
  calc
    count + 1 + ∑ index, (body index).size ≤ count + 1 + ∑ _index : Fin count, bound :=
      Nat.add_le_add_left (Finset.sum_le_sum (fun index _ => bounded index)) _
    _ = 1 + count * (bound + 1) := by
      simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.mul_add, Nat.mul_one]
      omega

end

end QuantumAlg.Circuit
