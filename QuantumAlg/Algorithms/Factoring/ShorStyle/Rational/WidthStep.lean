/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Parity.Step

/-! # Apply the same actual selected step at any adequate width -/

namespace QuantumAlg.Factoring.ShorStyle.Rational

open Canonical Canonical.DeclaredSource.Runtime Execution ClassicalRoutines CapacityRound

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private lemma parityAttempt_step_at_width {ctx : RuntimeCtx .quantum} {N width : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : DeclaredSource.RegisterBounds N width)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)
    (frame : FeedbackFrame modulus refs)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    (normalized : state.IsNormalized)
    (admitted : CapacityLoop.Admitted declared modulus refs state) :
    let env := CapacityQuery.environment bounds
    let actual := parityAttempt modulus refs wires
    let after := actual.execute env Reference state
    CapacityLoop.StepResult declared (CapacityLoop.nextInput modulus width)
      (CapacityLoop.nextFeedback refs) after ((actual.execute_mass env Reference state).trans
        normalized) (CapacityLoop.emptyMass refs state normalized) := by
  have adequate : modulusBits N ≤ width :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < (2 : Nat))).2 bounds.register_fits
  obtain ⟨extra, exactWidth⟩ := Nat.exists_eq_add_of_le adequate
  have padded : width = extra + modulusBits N := exactWidth.trans (Nat.add_comm _ _)
  clear exactWidth
  subst width
  exact parityAttempt_step declared bounds modulus refs wires frame state normalized admitted

end

end QuantumAlg.Factoring.ShorStyle.Rational
