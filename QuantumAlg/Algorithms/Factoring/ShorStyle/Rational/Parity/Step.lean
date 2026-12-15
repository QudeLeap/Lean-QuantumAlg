/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Even.Step
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Parity.Selection

/-! # The actual stored-parity dispatch preserves admission and its conditional failure bound -/

namespace QuantumAlg.Factoring.ShorStyle.Rational

open Canonical Canonical.DeclaredSource.Runtime Execution ClassicalRoutines CapacityRound

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- Every real selected step advances the common exact frame and preserves the success law. -/
lemma parityAttempt_step {ctx : RuntimeCtx .quantum} {N extra : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : DeclaredSource.RegisterBounds N (extra + modulusBits N))
    (modulus : CInputRef ctx (.unsignedWord (extra + modulusBits N + 1)))
    (refs : FeedbackRefs ctx (extra + modulusBits N))
    (wires : (CapacityQuery.layout (extra + modulusBits N)).wires = ctx.quantumLayout.wires)
    (frame : FeedbackFrame modulus refs)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model (extra + modulusBits N)).HiddenState ×
      History))
    (normalized : state.IsNormalized)
    (admitted : CapacityLoop.Admitted declared modulus refs state) :
    let width := extra + modulusBits N
    let env := CapacityQuery.environment bounds
    let actual := parityAttempt modulus refs wires
    let after := actual.execute env Reference state
    CapacityLoop.StepResult declared (CapacityLoop.nextInput modulus width)
      (CapacityLoop.nextFeedback refs) after ((actual.execute_mass env Reference state).trans
        normalized) (CapacityLoop.emptyMass refs state normalized) := by
  let width := extra + modulusBits N
  let env := CapacityQuery.environment bounds
  let actual := parityAttempt modulus refs wires
  let evenCode := evenAttempt modulus refs
  let oddCode := CapacityLoop.attempt modulus refs wires
  have law := parityAttempt_execute modulus refs wires env Reference state admitted.modulus_read
  by_cases even : Even N
  · rw [ite_eq_left even] at law
    let retag (entry : (CapacityQuery.model width).HiddenState × (History × evenCode.Path)) :
        (CapacityQuery.model width).HiddenState × (History × actual.Path) :=
      (entry.1, (entry.2.1, Sum.inr entry.2.2))
    have step := evenAttempt_step declared bounds even modulus refs frame state normalized admitted
    exact CapacityLoop.stepResult_transport (CapacityLoop.stepResult_mapHistory step retag)
      law.symm rfl
  · rw [ite_eq_right even] at law
    let retag (entry : (CapacityQuery.model width).HiddenState × (History × oddCode.Path)) :
        (CapacityQuery.model width).HiddenState × (History × actual.Path) :=
      (entry.1, (entry.2.1, Sum.inl entry.2.2))
    have step := CapacityLoop.attempt_step declared bounds ctx modulus refs wires frame state
      normalized admitted
    exact CapacityLoop.stepResult_transport (CapacityLoop.stepResult_mapHistory step retag)
      law.symm rfl

end

end QuantumAlg.Factoring.ShorStyle.Rational
