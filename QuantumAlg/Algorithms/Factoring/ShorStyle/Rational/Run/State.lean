/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Run.Reference
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Run.Seed
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Real.CapacityInput.State
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Real.CapacityInput.Reference
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Real.CapacityInput
import all QuantumAlg.Core.Execution.State.Readout
import all QuantumAlg.Core.Execution.Reference.Support
import all QuantumAlg.Core.Execution.SelectionAll.Reference

/-! # The actual Shor rational result retains the original zero bank and reference -/

namespace QuantumAlg.Factoring.ShorStyle.Rational

open Canonical Canonical.DeclaredSource.Runtime Execution
open RealTarget.CapacityInput

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private abbrev targetCount (width : Nat) (target : Real) :=
  max 1 (CapacityCalibration.shorCount width target)

private abbrev targetContext (width : Nat) (target : Real) : RuntimeCtx .quantum :=
  CapacityMachine.post (pre width) (noQuantum width) width (targetCount width target)

private def atTargetRun (width : Nat) (positive : 0 < width) (target : Real) :=
  Rational.runAtCount (pre width) (noQuantum width) width positive (modulusRef width)
    (targetCount width target)

private lemma entered_modulus {width : Nat} {Reference : Register} (witness : Witness width)
    (environment : (CapacityQuery.model width).Environment)
    (original : OracleInput (CapacityQuery.model width).classicalOracles (pre width) Reference)
    (legal : valid environment witness original.caller.localState) :
    let entered := original.state.mapClassical (fun entry => (entry.1, (entry.2, entry.1)))
    ∀ entry, 0 < (entered.block entry).mass → (entry.1.read (modulusRef width)).toNat =
      witness.modulus := by
  dsimp only
  intro entry present
  obtain ⟨source, equal, sourcePositive⟩ := (ExecutionState.mapClassical_block_mass_pos_iff
    original.state (fun item => (item.1, (item.2, item.1))) entry).mp present
  rw [← congrArg Prod.fst equal]
  exact supported_modulus witness environment original legal source sourcePositive

private lemma coefficient_reference {width : Nat} (positive : 0 < width) (target : Real)
    {Reference : Register} (witness : Witness width)
    (original : OracleInput (CapacityQuery.model width).classicalOracles (pre width) Reference)
    (legal : valid (CapacityQuery.environment (bounds witness)) witness original.caller.localState)
    (value : CShape.Value (.option (.unsignedWord width))) :
    let actual := atTargetRun width positive target
    let environment := CapacityQuery.environment (bounds witness)
    ∃ coefficient : ℂ, ∀ left right : Reference.Index,
      ExecutionState.referenceFiberSum (actual.execute environment Reference original.state)
        (fun entry _ => if actual.result entry = value then 1 else 0) left right =
      coefficient * original.state.referenceMarginal.matrix left right := by
  let environment := CapacityQuery.environment (bounds witness)
  let incoming := original.state.mapClassical (fun entry => (entry.1, (entry.2, entry.1)))
  let count := targetCount width target
  let actual := atTargetRun width positive target
  let weight := fun output => if output = value then (1 : ℂ) else 0
  obtain ⟨earlier, pullback⟩ := Rational.runAtCount_reference_pullback (pre width)
    (noQuantum width) width positive (modulusRef width) count witness.factors (bounds witness)
    incoming (original.state.mapClassical_normalized original.normalized
      (fun entry => (entry.1, (entry.2, entry.1))))
    (entered_modulus witness environment original legal) weight
  obtain ⟨representative, present⟩ := exists_positive original
  refine ⟨earlier representative.1, fun left right => ?_⟩
  have onInput := pullback left right
  refine onInput.trans ?_
  change ExecutionState.referenceFiberSum incoming (fun entry _ => earlier entry.1)
    left right = _
  rw [show incoming = original.state.mapClassical (fun entry =>
      (entry.1, (entry.2, entry.1))) from rfl, ExecutionState.referenceFiberSum_mapClassical]
  refine (ExecutionState.referenceFiberSum_congr_on_positive original.state
    (fun entry _ => earlier entry.1) (fun _ _ => earlier representative.1)
    ?_ left right).trans (ExecutionState.referenceFiberSum_constant_eq original.state _ left right)
  intro entry hasMass basis
  exact congrArg (fun initial => earlier initial.1)
    (positive_blocks_share_label witness environment original legal entry representative
      hasMass present)

/-- Each optional result keeps the complete zero bank jointly with the input Reference. -/
lemma run_output_mixed {width : Nat} (positive : 0 < width) (target : Real)
    {Reference : Register} (environment : (CapacityQuery.model width).Environment)
    (witness : Witness width)
    (original : OracleInput (CapacityQuery.model width).classicalOracles (pre width) Reference)
    (legal : valid environment witness original.caller.localState)
    (value : CShape.Value (.option (.unsignedWord width))) :
    let actual := atTargetRun width positive target
    let post := targetContext width target
    (bankPromise post original.caller).Holds
      (((actual.finalState environment Reference original.state).mapClassical
        actual.output.eval).block value) := by
  have sameEnvironment := legal.1
  subst environment
  let actual := atTargetRun width positive target
  let environment := CapacityQuery.environment (bounds witness)
  let post := targetContext width target
  let entered := original.state.mapClassical (fun entry => (entry.1, (entry.2, entry.1)))
  let executed := actual.execute environment Reference original.state
  let seed := post.quantumLayout.zeroLabel
  let observed := (executed.mapClassical actual.result).block value
  have physicalSeed : BasisSeeded.Holds seed executed :=
    Rational.runAtCount_seeded (pre width) (noQuantum width) width positive
      (modulusRef width) (targetCount width target) witness.factors (bounds witness) entered
      (original.state.mapClassical_normalized original.normalized
        (fun entry => (entry.1, (entry.2, entry.1))))
      (entered_modulus witness environment original legal)
  obtain ⟨coefficient, identical⟩ := coefficient_reference positive target witness original legal
    value
  have entries (left right : post.register.Index) (leftRef rightRef : Reference.Index) :
      observed.matrix (left, leftRef) (right, rightRef) =
        if left = seed ∧ right = seed then
          coefficient * original.state.referenceMarginal.matrix leftRef rightRef else 0 := by
    refine (BasisSeeded.readout_entry seed executed physicalSeed actual.output.eval value
      left right leftRef rightRef).trans ?_
    exact congrArg (fun value => if left = seed ∧ right = seed then value else 0)
      (identical leftRef rightRef)
  have normalized : original.state.referenceMarginal.IsNormalized :=
    (ExecutionState.referenceMarginal_mass original.state).trans original.normalized
  have actualMass := coefficient_eq_mass observed seed original.state.referenceMarginal
    normalized coefficient entries
  unfold bankPromise bankTarget
  refine AlgorithmRun.basisReference_readout_of_entries actual environment original seed value
    observed.mass ?_
  intro left right leftRef rightRef
  simpa only [actualMass] using entries left right leftRef rightRef


/-- The source result field is the carried option latch after the prescribed chronological heads. -/
def resultRef (width : Nat) (target : Real) :
    CInputRef (targetContext width target) (.option (.unsignedWord width)) :=
  .storage (CapacityLoop.finalFeedback (targetCount width target)
    (CapacityMachine.refs (pre width) (noQuantum width) width)).result.toCStorageRef

private lemma same_output (width : Nat) (positive : 0 < width) (count : Nat) :
    (Rational.runAtCount (pre width) (noQuantum width) width positive
      (modulusRef width) count).output =
    (CapacityMachine.runAtCount (pre width) (noQuantum width) width positive
      (modulusRef width) count).output := by
  cases count <;> rfl

private lemma target_readout (width : Nat) (positive : 0 < width) (target : Real) :
    (atTargetRun width positive target).output.eval = fun store => store.read
      (resultRef width target) := by
  unfold atTargetRun
  rw [same_output]
  exact runAtCount_readout width positive (targetCount width target)

private def targetState (width : Nat) (target : Real) {Reference : Register}
    (input : Input (pre width) Reference) :
    DensityOperator ((targetContext width target).register.prod Reference) :=
  bankTarget (targetContext width target) input.state.referenceMarginal

private lemma targetState_normalized (width : Nat) (target : Real) {Reference : Register}
    (input : Input (pre width) Reference) : (targetState width target input).mass = 1 :=
  bankTarget_normalized (targetContext width target) input

/-- Every actual factor observation requires the complete zero bank jointly with original input. -/
def targetStateRequirement (width : Nat) (target : Real) :
    StateRequirement (pre width) (targetContext width target) :=
  .jointReference Finset.univ (.read (resultRef width target))
    (fun Reference input _ => .mixed
      (DensityOperator.observeSelectionWithReference (targetContext width target).quantumLayout
        Finset.univ Reference (targetState width target input))
      ((DensityOperator.observeSelectionWithReference_mass
        (targetContext width target).quantumLayout Finset.univ Reference
        (targetState width target input)).trans (targetState_normalized width target input)))

/-- The same exact run meets the joint requirement for every supported result fiber. -/
lemma targetStateRequirement_holds (width : Nat) (positive : 0 < width) (target : Real)
    {Reference : Register} (environment : (CapacityQuery.model width).Environment)
    (witness : Witness width)
    (original : OracleInput (CapacityQuery.model width).classicalOracles (pre width) Reference)
    (legal : valid environment witness original.caller.localState) :
    (targetStateRequirement width target).Holds original.caller
      ((atTargetRun width positive target).finalState environment Reference original.state) := by
  intro value
  apply StatePromise.mixed_fullSelection (targetContext width target).quantumLayout
    Reference (targetState width target original.caller)
      (targetState_normalized width target original.caller)
  have proven := run_output_mixed positive target environment witness original legal value
  dsimp only at proven
  rw [target_readout width positive target] at proven
  exact proven


end

end QuantumAlg.Factoring.ShorStyle.Rational
