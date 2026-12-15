/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Even.Reference
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Parity.Selection
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.WidthStep
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Loop.Reference
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.Reference
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.Initialization

/-! # The complete actual parity loop transports joint Reference readouts -/

namespace QuantumAlg.Factoring.ShorStyle.Rational

open Canonical Canonical.DeclaredSource.Runtime Execution ClassicalRoutines
open CapacityRound CapacityLoop CapacityMachine

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private lemma parityAttempt_weight {N width : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : DeclaredSource.RegisterBounds N width)
    {ctx : RuntimeCtx .quantum} (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)
    (frame : FeedbackFrame modulus refs) {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    (admitted : Admitted declared modulus refs state)
    (weight : Store (next ctx width) → ℂ) :
    ∃ before : Store ctx → ℂ, ∀ left right : Reference.Index,
      ExecutionState.referenceFiberSum
        ((parityAttempt modulus refs wires).execute (CapacityQuery.environment bounds)
          Reference state) (fun entry _ => weight entry.1) left right =
      ExecutionState.referenceFiberSum state (fun entry _ => before entry.1) left right := by
  let env := CapacityQuery.environment bounds
  have selected := parityAttempt_execute modulus refs wires env Reference state
    admitted.modulus_read
  by_cases even : Even N
  · rw [ite_eq_left even] at selected
    obtain ⟨before, law⟩ := evenAttempt_pullsBack declared bounds even modulus refs weight
    refine ⟨before, fun left right => ?_⟩
    rw [selected, State.mapHistory]
    exact (ExecutionState.referenceFiberSum_mapClassical _ _ _ left right).trans
      (law state left right)
  · rw [ite_eq_right even] at selected
    obtain ⟨before, law⟩ := CapacityLoop.attempt_weight bounds modulus refs wires frame state
      admitted.seeded weight
    refine ⟨before, fun left right => ?_⟩
    rw [selected, State.mapHistory]
    exact (ExecutionState.referenceFiberSum_mapClassical _ _ _ left right).trans
      (law left right)

private lemma parityBody_weight {N width : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : DeclaredSource.RegisterBounds N width)
    (count : Nat) {ctx : RuntimeCtx .quantum}
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (refs : FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)
    (frame : FeedbackFrame modulus refs) {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    (normalized : state.IsNormalized) (admitted : Admitted declared modulus refs state)
    (weight : Store (context ctx width count) → ℂ) :
    ∃ before : Store ctx → ℂ, ∀ left right : Reference.Index,
      ExecutionState.referenceFiberSum
        ((parityBody count modulus refs wires).execute (CapacityQuery.environment bounds) Reference
          state) (fun entry _ => weight entry.1) left right =
        ExecutionState.referenceFiberSum state (fun entry _ => before entry.1) left right := by
  let environment := CapacityQuery.environment bounds
  induction count generalizing ctx History with
  | zero =>
      refine ⟨weight, fun left right => ?_⟩
      let identity := Circuit.id (allowAllocation := true) (model := CapacityQuery.model width) ctx
      change ExecutionState.referenceFiberSum (identity.execute environment Reference state)
        (fun entry _ => weight entry.1) left right = _
      have identityLaw := Circuit.execute_id (allowAllocation := true)
        (environment := environment) state
      rw [identityLaw, ExecutionState.referenceFiberSum_mapClassical]
  | succ count induction =>
      let first := parityAttempt modulus refs wires
      let later := parityBody count (nextInput modulus width) (nextFeedback refs) (nextWires wires)
      let advanced := first.execute environment Reference state
      have advancedNorm := (first.execute_mass environment Reference state).trans normalized
      have step := parityAttempt_step_at_width declared bounds modulus refs wires frame state
        normalized admitted
      obtain ⟨tailWeight, tailReference⟩ := induction (nextInput modulus width) (nextFeedback refs)
        (nextWires wires) (nextFeedback_frame modulus refs frame) advanced advancedNorm
        step.admitted weight
      obtain ⟨before, firstReference⟩ := parityAttempt_weight declared bounds modulus refs wires
        frame state admitted tailWeight
      refine ⟨before, fun left right => ?_⟩
      exact (Circuit.referenceFiberSum_execute_seq first later environment state weight left
        right).trans ((tailReference left right).trans (firstReference left right))

/-- The real loop and actual final pack pull the complete output Store weight back to the start. -/
private lemma parityCode_reference_pullback {N width : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : DeclaredSource.RegisterBounds N width)
    (count : Nat) {ctx : RuntimeCtx .quantum}
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (refs : FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)
    (frame : FeedbackFrame modulus refs) {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    (normalized : state.IsNormalized) (admitted : Admitted declared modulus refs state)
    (weight : Store (context ctx width count) → ℂ) :
    ∃ before : Store ctx → ℂ, ∀ left right : Reference.Index,
      ExecutionState.referenceFiberSum
        ((parityCode modulus refs wires count).execute (CapacityQuery.environment bounds) Reference
          state) (fun entry _ => weight entry.1) left right =
        ExecutionState.referenceFiberSum state (fun entry _ => before entry.1) left right := by
  let environment := CapacityQuery.environment bounds
  let repeated := parityBody count modulus refs wires
  let final := finalFeedback count refs
  let op := ClassicalOp.packOption (context ctx width count) (selectorInput final) final.result
  let pack := BitWord.instruction (execution := CapacityQuery.model width) op
  let entered := repeated.execute environment Reference state
  let pull := fun store : Store (context ctx width count) => weight (store.applyOp op)
  obtain ⟨before, bodyReference⟩ := parityBody_weight declared bounds count modulus refs wires
    frame state normalized admitted pull
  refine ⟨before, fun left right => ?_⟩
  refine (Circuit.referenceFiberSum_execute_seq repeated pack environment state weight
    left right).trans ?_
  change ExecutionState.referenceFiberSum
    ((BitWord.instruction (execution := CapacityQuery.model width) op).execute environment
      Reference entered) (fun entry _ => weight entry.1) left right = _
  rw [BitWord.bitWord_instruction_execute, ExecutionState.referenceFiberSum_mapClassical]
  exact bodyReference left right


/-- Actual execution transports any optional-factor readout weight back to the caller Store. -/
lemma runAtCount_reference_pullback (base : RuntimeCtx .quantum)
    (noQuantum : base.quantumWires = []) (width : Nat) (positive : 0 < width)
    (modulus : CInputRef base (.unsignedWord (width + 1))) (count : Nat) {N : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : DeclaredSource.RegisterBounds N width)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference ((CapacityQuery.model width).HiddenState × History))
    (normalized : state.IsNormalized)
    (legal : ∀ item, 0 < (state.block item).mass → (item.1.read modulus).toNat = N)
    (weight : CShape.Value (.option (.unsignedWord width)) → ℂ) :
    ∃ earlier : Store base → ℂ, ∀ left right : Reference.Index,
      let actual := runAtCount base noQuantum width positive modulus count
      ExecutionState.referenceFiberSum
        (actual.code.execute (CapacityQuery.environment bounds) Reference state)
        (fun entry _ => weight (actual.output.eval entry.1)) left right =
      ExecutionState.referenceFiberSum state (fun entry _ => earlier entry.1) left right := by
  cases count with
  | zero =>
      exact ⟨fun _ => weight .optionNone,
        fun left right => zero_reference_pullback base noQuantum width positive modulus bounds
          state weight left right⟩
  | succ count =>
      let environment := CapacityQuery.environment bounds
      let actual := runAtCount base noQuantum width positive modulus (count + 1)
      let initial := ready base noQuantum width
      let started := initial.execute environment Reference state
      let positioned := liftInput base noQuantum width modulus
      let references := refs base noQuantum width
      let wires := bankWires base noQuantum width
      let loop := parityCode positioned references wires (count + 1)
      let observe := fun store => weight (actual.output.eval store)
      have startedNorm := (initial.execute_mass environment Reference state).trans normalized
      have admitted := ready_admitted base noQuantum declared modulus environment state legal
      have frame := ready_frame base noQuantum width modulus
      obtain ⟨throughLoop, loopReference⟩ := parityCode_reference_pullback declared bounds
        (count + 1) positioned references wires frame started startedNorm admitted observe
      obtain ⟨earlier, readyReference⟩ := readyAt_pullsBack base noQuantum
        (CapacityZero.geometryIndex width) width (CapacityZero.geometry_width width)
        environment throughLoop
      refine ⟨earlier, fun left right => ?_⟩
      exact (Circuit.referenceFiberSum_execute_seq initial loop environment state observe left
        right).trans ((loopReference left right).trans (readyReference state left right))


end

end QuantumAlg.Factoring.ShorStyle.Rational
