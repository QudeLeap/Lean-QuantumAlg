/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import Mathlib.Data.List.OfFn

/-!
# Horner traversal with a separate first digit

Fixed frames sequence circuits. Shrinking frames compose gate builders so each
saved word is restored after the inner traversal.
-/

namespace QuantumAlg.MAU.Multiplication.HornerScan

universe u

noncomputable section

/-- A public-width sequence of actual selections with one doubling between adjacent bits. -/
def scan {U : Type u} (done : U) (seq : U → U → U) (double : U)
    (w : Nat) (stage : Fin w → U) : U :=
  (List.ofFn fun i => if i.val = 0 then stage i else seq double (stage i)).foldr seq done

/-- A repeated selection can read the next bit from a shrinking physical frame. -/
private lemma scan_step {U : Type u} (done : U) (seq : U → U → U)
    (assoc : ∀ a b c, seq (seq a b) c = seq a (seq b c)) (a d : U) (k : Nat) :
    scan done seq d (k + 2) (fun _ => a) =
      seq a (seq d (scan done seq d (k + 1) (fun _ => a))) := by
  unfold scan
  conv => lhs; rw [List.ofFn_succ, List.foldr_cons, List.ofFn_succ, List.foldr_cons]
  conv => rhs; rw [List.ofFn_succ, List.foldr_cons]
  simp only [Fin.val_zero, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, assoc]

end

end QuantumAlg.MAU.Multiplication.HornerScan
