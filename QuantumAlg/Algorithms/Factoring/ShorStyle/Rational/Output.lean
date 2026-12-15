/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Body.Failure
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Loop.Output

/-! # The original paid pack reports the earliest factor of the selected rational loop -/

namespace QuantumAlg.Factoring.ShorStyle.Rational

open Canonical Canonical.DeclaredSource.Runtime Execution ClassicalRoutines
open CapacityRound CapacityLoop

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- The actual final option instruction writes the logical read of the same persistent latches. -/
private lemma parityCode_outputPMF {ctx : RuntimeCtx .quantum} {width : Nat}
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (refs : FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires) (count : Nat)
    (environment : (CapacityQuery.model width).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    (normalized : state.IsNormalized) :
    let rounds := parityBody count modulus refs wires
    let actual := parityCode modulus refs wires count
    let final := finalFeedback count refs
    ((actual.execute environment Reference state).toPMF
      ((actual.execute_mass environment Reference state).trans normalized)).map
        (fun item => item.1.read (FirstAccepted.cellRead final.result)) =
      ((rounds.execute environment Reference state).toPMF
        ((rounds.execute_mass environment Reference state).trans normalized)).map
          (fun item => selectorValue final item.1) := by
  let rounds := parityBody count modulus refs wires
  let entered := rounds.execute environment Reference state
  let enteredNorm := (rounds.execute_mass environment Reference state).trans normalized
  let final := finalFeedback count refs
  let action := ClassicalOp.packOption (context ctx width count) (selectorInput final) final.result
  let packed := BitWord.instruction (execution := CapacityQuery.model width) action
  let completed := packed.execute environment Reference entered
  let completedNorm := (packed.execute_mass environment Reference entered).trans enteredNorm
  let actual := parityCode modulus refs wires count
  let after := actual.execute environment Reference state
  let afterNorm := (actual.execute_mass environment Reference state).trans normalized
  have sequence := Circuit.execute_seq (environment := environment) rounds packed state
  let read (store : Store (context ctx width count)) :=
    store.read (FirstAccepted.cellRead final.result)
  refine (mapped_readout completed after _ sequence completedNorm afterNorm
    (fun item => read item.1)).trans ?_
  have interpreted := BitWord.bitWord_instruction_execute (execution := CapacityQuery.model width)
    action environment entered
  refine (mapped_readout entered completed _ interpreted enteredNorm completedNorm
    (fun item => read item.1)).trans ?_
  apply congrArg (fun observe => (entered.toPMF enteredNorm).map observe)
  funext entry
  exact Store.read_applyOp_output entry.1 action


/-- The full loop and terminal option pack meet the geometric capacity success bound. -/
lemma parityCode_success_ge_power {N extra : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : DeclaredSource.RegisterBounds N (extra + modulusBits N)) (count : Nat)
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
    let actual := parityCode modulus refs wires count
    let environment := CapacityQuery.environment bounds
    let published := ((actual.execute environment Reference state).toPMF
      ((actual.execute_mass environment Reference state).trans normalized)).map
        (fun item => item.1.read (FirstAccepted.cellRead (finalFeedback count refs).result))
    1 - parityFailure N width ^ count ≤
      published.toOuterMeasure {value | AcceptedFactor declared value} := by
  let width := extra + modulusBits N
  let environment := CapacityQuery.environment bounds
  let rounds := parityBody count modulus refs wires
  let entered := rounds.execute environment Reference state
  let enteredNorm := (rounds.execute_mass environment Reference state).trans normalized
  let distribution := entered.toPMF enteredNorm
  let final := finalFeedback count refs
  let read := fun store => selectorValue final store
  let published := distribution.map (fun item => read item.1)
  have actual := parityCode_outputPMF modulus refs wires count environment state normalized
  have guarantee := parityBody_failure_le declared bounds count ctx modulus refs wires frame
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
      parityFailure N width ^ count := by
    rw [PMF.toOuterMeasure_map_apply]
    have scaled := mul_le_mul_left initialBound (parityFailure N width ^ count)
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

end QuantumAlg.Factoring.ShorStyle.Rational
