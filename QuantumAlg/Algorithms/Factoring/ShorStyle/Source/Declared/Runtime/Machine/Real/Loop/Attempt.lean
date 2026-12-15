/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Loop.Retained
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round.Failure
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round.Preservation

/-!
# The next actual chronological round uses the preserved state

The two new retained cells are always initialized. Their allocation keeps
the original modulus, first-success selector, and physical zero bank.
The actual subsequent reset and feedback supply precisely the next stage.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityLoop

open Execution ClassicalRoutines
open ClassicalRoutines.FirstAccepted.Direct
open CapacityRound

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private abbrev seqHistoryMap {Hidden History Left Right : Type}
    (entry : Hidden × ((History × Left) × Right)) : Hidden × (History × (Left × Right)) :=
  (entry.1, (entry.2.1.1, (entry.2.1.2, entry.2.2)))

private lemma execute_three_rebracket {model : ExecutionModel}
    {start one two finish : RuntimeCtx model.kind}
    (first : Circuit model start one) (second : Circuit model one two)
    (paid : Circuit model two finish) (environment : model.Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State start Reference (model.HiddenState × History)) :
    let middle := first.execute environment Reference state
    let ready := second.execute environment Reference middle
    let actual := paid.execute environment Reference ready
    (first.seq (second.seq paid)).execute environment Reference state =
      (actual.mapHistory seqHistoryMap).mapHistory seqHistoryMap := by
  let middle := first.execute environment Reference state
  let inner := Circuit.execute_seq (environment := environment) second paid middle
  let outer := Circuit.execute_seq (environment := environment) first (second.seq paid) state
  exact outer.trans (congrArg (fun observation : State finish Reference
    (model.HiddenState × ((History × first.Path) × (second.Path × paid.Path))) =>
      observation.mapHistory seqHistoryMap) inner)

private lemma stepResult_of_actual_sequence {N width : Nat}
    {start one two finish : RuntimeCtx .quantum}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (modulus : CInputRef finish (.unsignedWord (width + 1))) (refs : FeedbackRefs finish width)
    (first : Circuit (CapacityQuery.model width) start one)
    (second : Circuit (CapacityQuery.model width) one two)
    (paid : Circuit (CapacityQuery.model width) two finish)
    (env : (CapacityQuery.model width).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State start Reference ((CapacityQuery.model width).HiddenState × History))
    (normalized : state.IsNormalized) {incoming expected : ENNReal}
    (consistent : incoming = expected) :
    let oneState := first.execute env Reference state
    let twoState := second.execute env Reference oneState
    let entered := (second.execute_mass env Reference oneState).trans
      ((first.execute_mass env Reference state).trans normalized)
    let recorded := paid.execute env Reference twoState
    let recordedNorm := (paid.execute_mass env Reference twoState).trans entered
    StepResult declared modulus refs recorded recordedNorm incoming →
      let actual := first.seq (second.seq paid)
      StepResult declared modulus refs (actual.execute env Reference state)
        ((actual.execute_mass env Reference state).trans normalized) expected := by
  dsimp only
  intro result
  exact stepResult_transport
    (stepResult_mapHistory (stepResult_mapHistory result seqHistoryMap) seqHistoryMap)
    (execute_three_rebracket first second paid env state).symm consistent

private lemma retained_attempt_step {N extra : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : RegisterBounds N (extra + modulusBits N)) (ctx : RuntimeCtx .quantum)
    (modulus : CInputRef ctx (.unsignedWord (extra + modulusBits N + 1)))
    (refs : FeedbackRefs ctx (extra + modulusBits N))
    (wires : (CapacityQuery.layout (extra + modulusBits N)).wires = ctx.quantumLayout.wires)
    (frame : FeedbackFrame modulus refs)
    {Reference : Register} {History : Type} [Fintype History]
    (before : State (parameterized ctx (extra + modulusBits N)) Reference
      ((CapacityQuery.model (extra + modulusBits N)).HiddenState × History))
    (beforeNorm : before.IsNormalized)
    (entry : Admitted declared (liftSampleRead modulus (extra + modulusBits N))
      (feedbackAtSample refs) before) :
    let width := extra + modulusBits N
    let env := CapacityQuery.environment bounds
    let action := paidAttempt modulus refs wires
    let acted := action.execute env Reference before
    let actedNorm := (action.execute_mass env Reference before).trans beforeNorm
    StepResult declared (nextInput modulus width) (nextFeedback refs) acted actedNorm
      (emptyMass (feedbackAtSample refs) before beforeNorm) := by
  let width := extra + modulusBits N
  let env := CapacityQuery.environment bounds
  let readAtSample := liftSampleRead modulus width
  let refsAtSample := feedbackAtSample refs
  let action := paidAttempt modulus refs wires
  let acted := action.execute env Reference before
  let actedNorm := (action.execute_mass env Reference before).trans beforeNorm
  have geometry := feedbackAtSample_frame modulus refs frame
  have sampledSelector : (sampleCell ctx width).key ∉ (selectorInput refsAtSample).storageKeys := by
    rw [← sampled_selector]
    exact sample_separate (selectorInput refs)
  have parameterSelector :
      (parameterCell ctx width).key ∉ (selectorInput refsAtSample).storageKeys := by
    rw [← sampled_selector]
    exact parameter_separate (selectorInput refs)
  have preservation := attempt_preservation declared bounds (parameterized ctx width)
    (sampleWires wires) readAtSample (sampleCell ctx width) (parameterCell ctx width) refsAtSample
    (sample_separate modulus) (parameter_separate modulus) sample_parameter_separate
    sampledSelector parameterSelector geometry before
    entry.modulus_read entry.seeded
    entry.selector_sound beforeNorm
  have supportedActed (item) (positive : 0 < (acted.block item).mass) :
      (item.1.read (nextInput modulus width)).toNat = N ∧
      SoundOrEmpty declared (selectorValue (nextFeedback refs) item.1) ∧
      (Even N → selectorValue (nextFeedback refs) item.1 ≠ .optionNone) :=
    preservation item positive
  have actualSeed := attempt_seeded readAtSample (sampleCell ctx width) (parameterCell ctx width)
    refsAtSample (sampleWires wires) env before
  have actualFrame := liftFeedback_frame readAtSample refsAtSample geometry
  refine ⟨⟨fun value positive => (supportedActed value positive).1,
    fun value positive => (supportedActed value positive).2.1, actualSeed⟩, ?_, ?_⟩
  · intro odd
    exact attempt_failure_le declared odd bounds (parameterized ctx width) (sampleWires wires)
      readAtSample (sampleCell ctx width) (parameterCell ctx width) refsAtSample
      (sample_separate modulus) (parameter_separate modulus) sample_parameter_separate
      sampledSelector parameterSelector actualFrame.resultSelector actualFrame.distinct before
      entry.modulus_read entry.seeded beforeNorm
  · intro even
    exact emptyMass_zero_of_support (nextFeedback refs) acted actedNorm
      (fun value positive => (supportedActed value positive).2.2 even)

/-- One chronological attempt preserves the next entry domain and contracts failure. -/
lemma attempt_step {N extra : Nat} (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : RegisterBounds N (extra + modulusBits N)) (ctx : RuntimeCtx .quantum)
    (modulus : CInputRef ctx (.unsignedWord (extra + modulusBits N + 1)))
    (refs : FeedbackRefs ctx (extra + modulusBits N))
    (wires : (CapacityQuery.layout (extra + modulusBits N)).wires = ctx.quantumLayout.wires)
    (frame : FeedbackFrame modulus refs)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model (extra + modulusBits N)).HiddenState ×
      History))
    (normalized : state.IsNormalized) (admitted : Admitted declared modulus refs state) :
    let width := extra + modulusBits N
    let real := attempt modulus refs wires
    let environment := CapacityQuery.environment bounds
    let after := real.execute environment Reference state
    StepResult declared (nextInput modulus width) (nextFeedback refs) after
      ((real.execute_mass environment Reference state).trans normalized)
      (emptyMass refs state normalized) := by
  let width := extra + modulusBits N
  let env := CapacityQuery.environment bounds
  let first := sampleAllocation ctx width
  let second := parameterAllocation ctx width
  let before := retainedState (width := width) env state
  let beforeNorm := retained_normalized (width := width) env state normalized
  let action := paidAttempt modulus refs wires
  have ready := retained_entry declared ctx modulus refs env state normalized admitted
  have paid := retained_attempt_step declared bounds ctx modulus refs wires frame before
    beforeNorm ready.1
  exact stepResult_of_actual_sequence declared (nextInput modulus width) (nextFeedback refs)
    first second action env state normalized ready.2 paid

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityLoop
