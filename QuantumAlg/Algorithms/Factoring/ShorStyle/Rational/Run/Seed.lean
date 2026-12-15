/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.WidthStep
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.Seed
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.Initialization
import all QuantumAlg.Core.Execution.Basis.Seeded.Processing

/-! # The full selected actual run keeps its physical bank centered at zero -/

namespace QuantumAlg.Factoring.ShorStyle.Rational

open Canonical Canonical.DeclaredSource.Runtime Execution ClassicalRoutines
open CapacityLoop CapacityMachine CapacityRound

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private lemma parityBody_seeded {N width : Nat} (count : Nat) {ctx : RuntimeCtx .quantum}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : DeclaredSource.RegisterBounds N width)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (refs : FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)
    (frame : FeedbackFrame modulus refs)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    (normalized : state.IsNormalized) (admitted : Admitted declared modulus refs state) :
    let environment := CapacityQuery.environment bounds
    BasisSeeded.Holds (context ctx width count).quantumLayout.zeroLabel
      ((parityBody count modulus refs wires).execute environment Reference state) := by
  let environment := CapacityQuery.environment bounds
  induction count generalizing ctx History with
  | zero =>
      change BasisSeeded.Holds ctx.quantumLayout.zeroLabel
        ((Circuit.id (model := CapacityQuery.model width) ctx).execute
          environment Reference state)
      rw [Circuit.execute_id]
      exact BasisSeeded.mapStore _ state admitted.seeded id
        (fun entry => (entry.2.1, (entry.2.2, ())))
  | succ count induction =>
      let first := parityAttempt modulus refs wires
      let later := parityBody count (nextInput modulus width) (nextFeedback refs) (nextWires wires)
      have step := parityAttempt_step_at_width declared bounds modulus refs wires frame state
        normalized admitted
      exact BasisSeeded.seq (environment := environment) first later _ state
        (induction (nextInput modulus width) (nextFeedback refs) (nextWires wires)
          (nextFeedback_frame modulus refs frame) (first.execute environment Reference state)
          ((first.execute_mass environment Reference state).trans normalized) step.admitted)

/-- Actual repetition and the paid classical finish preserve physical zero in every store fiber. -/
private lemma parityCode_seeded {N width : Nat} {ctx : RuntimeCtx .quantum}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : DeclaredSource.RegisterBounds N width)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : FeedbackRefs ctx width) (wires : (CapacityQuery.layout width).wires =
      ctx.quantumLayout.wires) (count : Nat) (frame : FeedbackFrame modulus refs)
    {Reference : Register}
    {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    (normalized : state.IsNormalized) (admitted : Admitted declared modulus refs state) :
    let environment := CapacityQuery.environment bounds
    BasisSeeded.Holds (context ctx width count).quantumLayout.zeroLabel
      ((parityCode modulus refs wires count).execute environment Reference state) := by
  let environment := CapacityQuery.environment bounds
  let repeated := parityBody count modulus refs wires
  let final := finalFeedback count refs
  let action := ClassicalOp.packOption (context ctx width count) (selectorInput final) final.result
  let finish := BitWord.instruction (execution := CapacityQuery.model width) action
  let entered := repeated.execute environment Reference state
  have preserved := parityBody_seeded count declared bounds modulus refs wires frame state
    normalized admitted
  refine BasisSeeded.seq (environment := environment) repeated finish _ state ?_
  dsimp only [finish]
  rw [BitWord.bitWord_instruction_execute]
  exact BasisSeeded.mapStore _ entered preserved
    (fun store => (BitWord.instructionStep (execution := CapacityQuery.model width) action store).1)
    (fun entry => (entry.2.1, (entry.2.2,
      (BitWord.instructionStep (execution := CapacityQuery.model width) action entry.1).2)))


variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (width : Nat)

/-- Every path of this actual initializer and retry loop finishes with its whole bank in zero. -/
lemma runAtCount_seeded (positive : 0 < width) {N : Nat}
    (modulus : CInputRef base (.unsignedWord (width + 1))) (count : Nat)
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : DeclaredSource.RegisterBounds N width)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference ((CapacityQuery.model width).HiddenState × History))
    (normalized : state.IsNormalized)
    (legal : ∀ item, 0 < (state.block item).mass → (item.1.read modulus).toNat = N) :
    let environment := CapacityQuery.environment bounds
    BasisSeeded.Holds (post base noQuantum width count).quantumLayout.zeroLabel
      ((runAtCount base noQuantum width positive modulus count).code.execute
        environment Reference state) := by
  let environment := CapacityQuery.environment bounds
  cases count with
  | zero => exact CapacityZero.run_seeded base noQuantum width positive environment state
  | succ count =>
      let initial := ready base noQuantum width
      let placed := liftInput base noQuantum width modulus
      let references := refs base noQuantum width
      let wires := bankWires base noQuantum width
      let loop := parityCode placed references wires (count + 1)
      exact BasisSeeded.seq (environment := environment) initial loop _ state
        (parityCode_seeded declared bounds placed references wires (count + 1)
          (ready_frame base noQuantum width modulus) (initial.execute environment Reference state)
          ((initial.execute_mass environment Reference state).trans normalized)
          (ready_admitted base noQuantum declared modulus environment state legal))


end

end QuantumAlg.Factoring.ShorStyle.Rational
