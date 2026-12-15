/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Loop.Probability
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Loop.Pack

/-!
# The real final option pack reports the earliest verified factor

The caller observes the output of the paid final instruction. The same
persistent first-success value supplies its complete finite distribution.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityLoop

open Execution ClassicalRoutines CapacityRound

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- The public result event names the two exact declared factors. -/
def AcceptedFactor {N width : Nat} (declared : NumberTheory.Factoring.SemiprimeFactorModel N) :
    (CShape.option (.unsignedWord width)).Value → Prop
  | .optionNone => False
  | .optionSome word => word.toNat = declared.leftFactor ∨ word.toNat = declared.rightFactor

/-- The full loop and terminal option pack meet the geometric capacity success bound. -/
lemma code_success_ge_power {N extra : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : RegisterBounds N (extra + modulusBits N)) (count : Nat)
    (ctx : RuntimeCtx .quantum)
    (modulus : CInputRef ctx (.unsignedWord (extra + modulusBits N + 1)))
    (refs : FeedbackRefs ctx (extra + modulusBits N))
    (wires : (CapacityQuery.layout (extra + modulusBits N)).wires = ctx.quantumLayout.wires)
    (frame : FeedbackFrame modulus refs)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model (extra + modulusBits N)).HiddenState ×
      History))
    (normalized : state.IsNormalized) (entry : Admitted declared modulus refs state) :
    let width := extra + modulusBits N
    let actual := code modulus refs wires count
    let environment := CapacityQuery.environment bounds
    let published := ((actual.execute environment Reference state).toPMF
      ((actual.execute_mass environment Reference state).trans normalized)).map
        (fun item => item.1.read (FirstAccepted.cellRead (finalFeedback count refs).result))
    1 - failureRatio width ^ count ≤
      published.toOuterMeasure {value | AcceptedFactor declared value} := by
  let width := extra + modulusBits N
  let environment := CapacityQuery.environment bounds
  let rounds := body count modulus refs wires
  let entered := rounds.execute environment Reference state
  let enteredNorm := (rounds.execute_mass environment Reference state).trans normalized
  let distribution := entered.toPMF enteredNorm
  let final := finalFeedback count refs
  let read := fun store => selectorValue final store
  let published := distribution.map (fun item => read item.1)
  have actual := code_outputPMF modulus refs wires count environment state normalized
  have guarantee := body_failure_le declared bounds count ctx modulus refs wires frame
    state normalized entry
  have initialBound : emptyMass refs state normalized ≤ 1 := by
    unfold emptyMass
    calc
      _ ≤ (state.toPMF normalized).toOuterMeasure Set.univ :=
        (state.toPMF normalized).toOuterMeasure.mono (Set.subset_univ _)
      _ = 1 := by
        rw [PMF.toOuterMeasure_apply, Set.indicator_univ]
        exact (state.toPMF normalized).tsum_coe
  have bounded : published.toOuterMeasure {value | value = .optionNone} ≤
      failureRatio width ^ count := by
    rw [PMF.toOuterMeasure_map_apply]
    have scaled := mul_le_mul_left initialBound (failureRatio width ^ count)
    rw [one_mul] at scaled
    exact guarantee.2.trans scaled
  have sound : published.toOuterMeasure {value | value ≠ .optionNone} ≤
      published.toOuterMeasure {value | AcceptedFactor declared value} := by
    apply PMF.toOuterMeasure_mono
    rintro value ⟨present, supported⟩
    obtain ⟨item, enteredSupport, same⟩ := (PMF.mem_support_map_iff _ _ _).1 supported
    have positive :=
      (ExecutionState.mem_support_toPMF_iff entered enteredNorm item).1 enteredSupport
    cases value with
    | optionNone => exact False.elim (present rfl)
    | optionSome word =>
      cases word with
      | unsignedWord numeric => exact guarantee.1 item positive numeric same
  dsimp only
  rw [actual]
  refine le_trans ?_ sound
  rw [PMF.eventProbability_eq_one_sub_complement]
  simp only [not_not]
  exact tsub_le_tsub_left bounded 1

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityLoop
