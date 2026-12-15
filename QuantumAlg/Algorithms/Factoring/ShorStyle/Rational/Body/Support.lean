/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.HistorySupport
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.WidthStep

/-! # Every supported run retains the actual selected parity at all chronological attempts -/

namespace QuantumAlg.Factoring.ShorStyle.Rational

open Canonical Canonical.DeclaredSource.Runtime Execution ClassicalRoutines
open CapacityRound CapacityLoop

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private def BodySupport {width : Nat} (N count : Nat) : ∀ {ctx : RuntimeCtx .quantum}
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (refs : FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires),
      (parityBody count modulus refs wires).Path → Prop :=
  match count with
  | 0 => fun _ _ _ _ => True
  | count + 1 => fun modulus refs wires path =>
      BranchSupport modulus refs wires N path.1 ∧
        BodySupport N count (nextInput modulus width) (nextFeedback refs) (nextWires wires) path.2

private lemma parityBody_supported {N width : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : DeclaredSource.RegisterBounds N width) (count : Nat)
    (ctx : RuntimeCtx .quantum)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (refs : FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)
    (frame : FeedbackFrame modulus refs)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    (normalized : state.IsNormalized) (admitted : Admitted declared modulus refs state) :
    let env := CapacityQuery.environment bounds
    let code := parityBody count modulus refs wires
    let after := code.execute env Reference state
    ∀ entry, 0 < (after.block entry).mass → BodySupport N count modulus refs wires entry.2.2.2 := by
  let env := CapacityQuery.environment bounds
  induction count generalizing ctx History with
  | zero =>
      dsimp only [BodySupport]
      intro _ _
      exact True.intro
  | succ count induction =>
      let first := parityAttempt modulus refs wires
      let nextModulus := nextInput modulus width
      let nextRefs := nextFeedback refs
      let nextLayout := nextWires wires
      let rest := parityBody count nextModulus nextRefs nextLayout
      let middle := first.execute env Reference state
      let middleNorm := (first.execute_mass env Reference state).trans normalized
      let after := rest.execute env Reference middle
      let retag (history : (CapacityQuery.model width).HiddenState ×
          ((History × first.Path) × rest.Path)) :=
        (history.1, (history.2.1.1, (history.2.1.2, history.2.2)))
      have law := Circuit.execute_seq (environment := env) first rest state
      have step := parityAttempt_step_at_width declared bounds modulus refs wires frame state
        normalized admitted
      have headSupport := parityAttempt_supported modulus refs wires env Reference state
        admitted.modulus_read
      have tail := induction (next ctx width) nextModulus nextRefs nextLayout
        (nextFeedback_frame modulus refs frame) middle middleNorm step.admitted
      dsimp only
      intro entry positive
      change 0 < (((first.seq rest).execute env Reference state).block entry).mass at positive
      rw [law] at positive
      obtain ⟨source, equal, present⟩ := positive_history_source after retag entry positive
      have samePath : (source.2.2.1.2, source.2.2.2) = entry.2.2.2 :=
        congrArg (·.2.2.2) equal
      change BranchSupport modulus refs wires N entry.2.2.2.1 ∧
        BodySupport N count nextModulus nextRefs nextLayout entry.2.2.2.2
      rw [← samePath]
      exact ⟨execute_preserves_history_support rest env middle middleNorm
        (fun history => BranchSupport modulus refs wires N history.2) headSupport source present,
        tail source present⟩

end

end QuantumAlg.Factoring.ShorStyle.Rational
