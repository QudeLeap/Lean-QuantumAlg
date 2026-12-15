/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Even.Record
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Loop.Domain
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round.Preservation
import all QuantumAlg.Core.Execution.Basis.Seeded.Processing

/-! # Actual paid even recovery and feedback produce the next admitted store -/

namespace QuantumAlg.Factoring.ShorStyle.Rational

open Canonical Canonical.DeclaredSource.Runtime Execution ClassicalRoutines
open ClassicalRoutines.FirstAccepted.Direct
open CapacityRound

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private lemma admitted_two {N width : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : DeclaredSource.RegisterBounds N width) (even : Even N) :
    SoundOrEmpty declared (.optionSome (CShape.wordOfNat width 2)) := by
  have fits : 2 < 2 ^ width := declared.modulus_gt_two.trans_le bounds.register_fits
  intro word same
  have value : word.val = 2 := by
    have := congrArg (fun output : (CShape.option (.unsignedWord width)).Value =>
      (CShape.unpackOption output).second.toNat) same
    change 2 % (2 ^ width) = word.val at this
    exact this.symm.trans (Nat.mod_eq_of_lt fits)
  rw [value]
  exact declared.nontrivial_factor_eq_declared (even_iff_two_dvd.mp even) (by decide)
    declared.modulus_gt_two


private abbrev actualEven {ctx : RuntimeCtx .quantum} {width : Nat}
    (modulus : CInputRef (CapacityObservation.post ctx width) (.unsignedWord (width + 1)))
    (parameter : CInputRef (CapacityObservation.post ctx width) (ParameterShape width))
    (refs : FeedbackRefs ctx width) :=
  evenRecover modulus parameter (FirstAccepted.cellRead (CapacityObservation.phaseRef ctx width))
    (liftFeedback refs).result

/-- The real paid even arm preserves the borrowed modulus and seed, and the latch holds a factor. -/
private lemma even_feedback_complete {ctx : RuntimeCtx .quantum} {N width : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : DeclaredSource.RegisterBounds N width) (even : Even N)
    (modulus : CInputRef (CapacityObservation.post ctx width) (.unsignedWord (width + 1)))
    (parameter : CInputRef (CapacityObservation.post ctx width) (ParameterShape width))
    (refs : FeedbackRefs ctx width) (frame : FeedbackFrame modulus (liftFeedback refs))
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (CapacityObservation.post ctx width) Reference
      ((CapacityQuery.model width).HiddenState × History))
    (admitted : CapacityLoop.Admitted declared modulus (liftFeedback refs) state) :
    let env := CapacityQuery.environment bounds
    let code := (actualEven modulus parameter refs).seq (feedback refs)
    let output := code.execute env Reference state
    CapacityLoop.Admitted declared modulus (liftFeedback refs) output ∧
      ∀ entry, 0 < (output.block entry).mass →
        CapacityLoop.selectorValue (liftFeedback refs) entry.1 ≠ .optionNone := by
  let env := CapacityQuery.environment bounds
  let post := CapacityObservation.post ctx width
  let localRefs := liftFeedback refs
  let recovery := actualEven modulus parameter refs
  let latch := feedback refs
  let code := recovery.seq latch
  let recovered := recovery.execute env Reference state
  obtain ⟨record, executes, correct⟩ := evenRecover_record declared bounds even modulus parameter
    (FirstAccepted.cellRead (CapacityObservation.phaseRef ctx width)) localRefs.result
  have recoveryLaw : recovered = state.mapClassical (fun item =>
      ((record item.1).1, (item.2.1, (item.2.2, (record item.1).2)))) :=
    executes Reference state
  let seen (store : Store post) := (store.read modulus).toNat = N ∧
    SoundOrEmpty declared (CapacityLoop.selectorValue localRefs store) ∧
    CapacityLoop.selectorValue localRefs store ≠ .optionNone
  have law := Circuit.execute_sequenceStoreRecord recovery latch env record
    (feedbackRecord refs) executes
    (fun reference history _ input =>
      Optional.into_execute (model := CapacityQuery.model width) (environment := env)
        (FirstAccepted.cellRead localRefs.result) localRefs.selector reference input)
    Reference state
  have positive_read : ∀ entry, 0 < ((code.execute env Reference state).block entry).mass →
      seen entry.1 := by
    intro entry positive
    rw [law] at positive
    obtain ⟨source, same, supported⟩ :=
      (ExecutionState.mapClassical_block_mass_pos_iff state
        (fun item =>
          let result := Circuit.sequenceStoreRecord recovery latch record (feedbackRecord refs)
            item.1
          (result.1, (item.2.1, (item.2.2, result.2)))) entry).mp positive
    have observed := correct source.1 (admitted.modulus_read source supported)
    have modulusAfter : ((record source.1).1.read modulus).toNat = N :=
      (congrArg CShape.Value.toNat (observed.2 modulus frame.resultModulus)).trans
        (admitted.modulus_read source supported)
    have prior : SoundOrEmpty declared (CapacityLoop.selectorValue localRefs
        (record source.1).1) := by
      change SoundOrEmpty declared (CShape.packOption
        ((record source.1).1.read (selectorInput localRefs)))
      rw [observed.2 (selectorInput localRefs) frame.resultSelector]
      exact admitted.selector_sound source supported
    have outputSound : SoundOrEmpty declared
        ((record source.1).1.read (FirstAccepted.cellRead localRefs.result)) := by
      rw [observed.1]
      exact admitted_two declared bounds even
    have valid := feedback_preserves_domain declared modulus refs frame (record source.1).1
      modulusAfter prior outputSound (fun _ => observed.1)
    have resultStore := congrArg Prod.fst same
    change (feedbackRecord refs (record source.1).1).1 = entry.1 at resultStore
    rw [← resultStore]
    exact ⟨valid.1, valid.2.1, valid.2.2 even⟩
  have recoverySeed : BasisSeeded.Holds post.quantumLayout.zeroLabel recovered := by
    rw [recoveryLaw]
    exact BasisSeeded.mapStore _ state admitted.seeded (fun store => (record store).1)
      (fun item => (item.2.1, (item.2.2, (record item.1).2)))
  have outputSeed := BasisSeeded.seq recovery latch env post.quantumLayout.zeroLabel state
    (feedback_seeded refs env recovered recoverySeed)
  exact ⟨⟨fun entry support => (positive_read entry support).1,
    fun entry support => (positive_read entry support).2.1, outputSeed⟩,
    fun entry support => (positive_read entry support).2.2⟩

end

end QuantumAlg.Factoring.ShorStyle.Rational
