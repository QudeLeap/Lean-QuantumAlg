/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Loop.Attempt

/-!
# Failure of the real chronological first-success loop

The bound is conditional on the supported actual input records of each
attempt. It applies to an arbitrary mixed state and Reference. Only the
finite history is reassociated between the actual sequential circuits.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityLoop

open Execution ClassicalRoutines CapacityRound

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- The actual retained selector stays sound, and its empty mass has the geometric bound. -/
lemma body_failure_le {N extra : Nat} (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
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
    let actual := body count modulus refs wires
    let environment := CapacityQuery.environment bounds
    let after := actual.execute environment Reference state
    let afterNorm := (actual.execute_mass environment Reference state).trans normalized
    (∀ item, 0 < (after.block item).mass →
      SoundOrEmpty declared (selectorValue (finalFeedback count refs) item.1)) ∧
    emptyMass (finalFeedback count refs) after afterNorm ≤
      emptyMass refs state normalized * failureRatio width ^ count := by
  let width := extra + modulusBits N
  let environment := CapacityQuery.environment bounds
  induction count generalizing ctx History with
  | zero =>
    dsimp only [body, finalFeedback]
    let skip := Circuit.id (model := CapacityQuery.model width) (allowAllocation := true) ctx
    let after := skip.execute environment Reference state
    let afterNorm := (skip.execute_mass environment Reference state).trans normalized
    have law := Circuit.execute_id (environment := environment) (allowAllocation := true) state
    refine ⟨?_, ?_⟩
    · intro item positive
      obtain ⟨store, hidden, prior, historyUnit⟩ := item
      cases historyUnit
      have same := Circuit.circuit_execute_id_block (allowAllocation := true)
        environment state store hidden prior
      have mass := congrArg DensityOperator.mass same
      exact entry.selector_sound (store, (hidden, prior)) (mass ▸ positive)
    · have preserved := mapped_readout state after _ law normalized afterNorm
        (fun item => selectorValue refs item.1)
      have mass := congrArg
        (fun d : PMF (CShape.option (.unsignedWord width)).Value =>
          d.toOuterMeasure {value | value = .optionNone}) preserved
      rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply] at mass
      have sameMass : emptyMass refs after afterNorm = emptyMass refs state normalized := mass
      change emptyMass refs after afterNorm ≤
        emptyMass refs state normalized * failureRatio width ^ 0
      rw [sameMass, pow_zero, mul_one]
  | succ count induction =>
    let actual := attempt modulus refs wires
    let nextState := actual.execute environment Reference state
    let nextNorm := (actual.execute_mass environment Reference state).trans normalized
    let nextModulus := nextInput modulus width
    let nextRefs := nextFeedback refs
    let nextLayout := nextWires wires
    have one := attempt_step declared bounds ctx modulus refs wires frame state normalized entry
    have nextFrame := nextFeedback_frame modulus refs frame
    have rest := induction (next ctx width) nextModulus nextRefs nextLayout nextFrame
      nextState nextNorm one.admitted
    have contracted : emptyMass nextRefs nextState nextNorm ≤
        emptyMass refs state normalized * failureRatio width := by
      by_cases even : Even N
      · exact le_trans (le_of_eq (one.even even)) bot_le
      · exact one.odd even
    let remaining := body count nextModulus nextRefs nextLayout
    let remainingState := remaining.execute environment Reference nextState
    let remainingNorm := (remaining.execute_mass environment Reference nextState).trans nextNorm
    let rebracket (record : (CapacityQuery.model width).HiddenState ×
        ((History × actual.Path) × remaining.Path)) :=
      (record.1, (record.2.1.1, (record.2.1.2, record.2.2)))
    let recorded := remainingState.mapHistory rebracket
    let recordedNorm := (State.mapHistory_mass remainingState rebracket).trans remainingNorm
    change (∀ item, 0 < (recorded.block item).mass →
      SoundOrEmpty declared (selectorValue (finalFeedback count nextRefs) item.1)) ∧
      emptyMass (finalFeedback count nextRefs) recorded recordedNorm ≤
        emptyMass refs state normalized * failureRatio width ^ (count + 1)
    refine ⟨?_, ?_⟩
    · intro item positive
      exact State.supported_store_mapHistory remainingState rebracket
        (fun store => SoundOrEmpty declared (selectorValue (finalFeedback count nextRefs) store))
        rest.1 item positive
    · dsimp only [recorded]
      rw [emptyMass_mapHistory]
      refine rest.2.trans ((mul_le_mul_left contracted _).trans ?_)
      rw [mul_assoc, pow_succ']

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityLoop
