/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream.ClassicalPool
import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Measured.Runtime.Power.ClassicalPool

/-! # Closed-form opcode pool of the original reversed exponent sequence -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream

noncomputable section

open Execution ClassicalRoutines.Modular
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured.Runtime
open MAU.Exponentiation.Gidney.Measured.Runtime

private lemma suffix_step {α : Type} [AddCommMonoid α] (slots : Nat)
    (copy prepare square : α) :
    (copy + slots • square + prepare) + (slots • (copy + prepare) +
      Nat.choose slots 2 • square) =
        (slots + 1) • (copy + prepare) + (slots + Nat.choose slots 2) • square := by
  rw [succ_nsmul, add_nsmul]
  ac_rfl

private lemma folded_opcodes {α : Type} [AddCommMonoid α] (bits : Nat)
    (copy prepare square : α) (fold : Nat → Nat → α)
    (base : ∀ position, fold 0 position = 0)
    (step : ∀ remaining position,
      fold (remaining + 1) position =
        ((copy + (bits - (position + 1)) • square) + prepare) +
          fold remaining (position + 1))
    (remaining position : Nat) (complete : position + remaining = bits) :
    fold remaining position =
      remaining • (copy + prepare) + Nat.choose remaining 2 • square := by
  induction remaining generalizing position with
  | zero => simp [base]
  | succ remaining earlier =>
      have next : position + 1 + remaining = bits := by omega
      have exponent : bits - (position + 1) = remaining := by omega
      have triangular : Nat.choose (remaining + 1) 2 =
          remaining + Nat.choose remaining 2 := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
      rw [step, earlier (position + 1) next, exponent, triangular]
      exact suffix_step remaining copy prepare square

/-- Each selected exponent contributes its exact number of paid preparation squarings. -/
lemma suffixClassicalBudget_eq_closed (width bits remaining position : Nat)
    (complete : position + remaining = bits) :
    suffixClassicalBudget (width + 1) bits remaining position =
      remaining • (ResourcePool.singleton
        (.classicalOperation (BitWord.selectedCoordinate (.wordUnary .copy (width + 1)))) +
        Prepared.preparedClassicalBudget (width + 1)) +
      Nat.choose remaining 2 • NativePower.multiplyEnvelope model (width + 1) := by
  let copy : ResourcePool model :=
    ResourcePool.singleton
      (.classicalOperation (BitWord.selectedCoordinate (.wordUnary .copy (width + 1))))
  let ready : ResourcePool model := Prepared.preparedClassicalBudget (width + 1)
  let square : ResourcePool model := NativePower.multiplyEnvelope model (width + 1)
  let fold : Nat → Nat → ResourcePool model := suffixClassicalBudget (width + 1) bits
  exact folded_opcodes bits copy ready square fold (fun _ => rfl) (fun _ _ => rfl)
    remaining position complete

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream
