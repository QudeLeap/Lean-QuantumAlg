/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.Switch.Bit
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Even.Attempt
import all QuantumAlg.Algorithms.Factoring.ShorStyle.FactorRecovery.Guard.Arithmetic
import all QuantumAlg.Core.Execution.Interpret.Laws

/-! # The selected rational branch is determined by the original supported stored modulus -/

namespace QuantumAlg.Factoring.ShorStyle.Rational

open Canonical Canonical.DeclaredSource.Runtime Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private lemma actual_parity {ctx : RuntimeCtx .quantum} {width N : Nat}
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (store : Store ctx)
    (represented : (store.read modulus).toNat = N) :
    (store.read (.wordBitGet modulus (Fin.last width))).toBool = !(decide (Even N)) := by
  have not_eval (value : CShape.Value .bit) :
      (Resource.BitOpcode.eval .not value).toBool = Bool.not value.toBool := by
    cases value with
    | bit value => cases value <;> rfl
  have proof := FactorRecovery.NativeFactorTail.evenOrder_eval (store.read modulus)
  rw [not_eval, represented] at proof
  have shifted : Bool.not ((store.read (.wordBitGet modulus (Fin.last width))).toBool) =
      decide (Even N) := proof
  simpa only [Bool.not_not] using congrArg Bool.not shifted

/-- The real attempt chooses the correct physical arm without changing its store or reference. -/
lemma parityAttempt_execute {ctx : RuntimeCtx .quantum} {width N : Nat}
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : CapacityRound.FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)
    (environment : (CapacityQuery.model width).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    (legal : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N) :
    (parityAttempt modulus refs wires).execute environment Reference state =
      if Even N then ((evenAttempt modulus refs).execute environment Reference state).mapHistory
        (fun history => (history.1, (history.2.1, Sum.inr history.2.2)))
      else
        ((CapacityLoop.attempt modulus refs wires).execute environment Reference state).mapHistory
          (fun history => (history.1, (history.2.1, Sum.inl history.2.2))) := by
  unfold parityAttempt
  by_cases even : Even N
  · rw [ite_eq_left even]
    exact Circuit.execute_ifBit_fixed (.wordBitGet modulus (Fin.last width))
      (CapacityLoop.attempt modulus refs wires) (evenAttempt modulus refs) environment Reference
      state false (fun entry present => by
        simp only [actual_parity modulus entry.1 (legal entry present), decide_eq_true even,
          Bool.not_true])
  · rw [ite_eq_right even]
    exact Circuit.execute_ifBit_fixed (.wordBitGet modulus (Fin.last width))
      (CapacityLoop.attempt modulus refs wires) (evenAttempt modulus refs) environment Reference
      state true (fun entry present => by
        simp only [actual_parity modulus entry.1 (legal entry present), decide_eq_false even,
          Bool.not_false])

end

end QuantumAlg.Factoring.ShorStyle.Rational
