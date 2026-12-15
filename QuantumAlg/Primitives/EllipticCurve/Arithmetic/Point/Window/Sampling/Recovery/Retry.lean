/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Composition.Range.Prefix
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Sampling.Failure

/-!
# Conditional failure on the same retained bank and original accepted bit

The false input blocks keep their original subnormalized matrices. Each paid
attempt consumes a fresh sample on those blocks. The true input blocks can
contribute no terminal failure when the actual round preserves acceptance.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

noncomputable section

open Execution
open scoped BigOperators
open ClassicalRoutines.EllipticCurve.CandidateCheck.Native

private def acceptedEffect {kind : ProblemKind} {ctx : RuntimeCtx kind} {R : Register}
    (read : Store ctx → Bool) (wanted : Bool) (store : Store ctx) :
    Effect (ctx.register.prod R) :=
  if read store = wanted then Effect.one _ else Effect.zero _

variable {model : ExecutionModel}
  {ctx : RuntimeCtx model.kind} {R : Register}

private lemma failed_input_support {H : Type} [Fintype H]
    (state : State ctx R (model.HiddenState × H)) (read : Store ctx → Bool)
    (legal : Store ctx → Prop)
    (supported : ∀ entry, 0 < (state.block entry).mass → legal entry.1)
    (entry : Store ctx × (model.HiddenState × H))
    (positive : 0 < ((state.selectClassical (fun value => read value.1) false).block entry).mass) :
    legal entry.1 := by
  have flag := selected_supported state (fun value => read value.1) false entry positive
  exact supported entry (by simpa only [ExecutionState.selectClassical_block, flag, ite_true]
    using positive)

private lemma acceptedFiber_failure_zero {H : Type} [Fintype H]
    (state : State ctx R (model.HiddenState × H)) (read : Store ctx → Bool)
    (stable : ∀ entry, 0 < (state.block entry).mass → read entry.1 = true) :
    state.effectWeight (fun entry => acceptedEffect read false entry.1) = 0 := by
  have gated := gated_weight_supported state (fun entry => read entry.1) true false
    (fun _ => Effect.one _) stable
  simpa only [acceptedEffect, Bool.true_eq_false, ite_false] using gated

private def flagEffect {Label : Type} {Register : QuantumAlg.Register}
    (read : Label → Bool) (wanted : Bool) (value : Label) : Effect Register :=
  if read value = wanted then Effect.one _ else Effect.zero _

private lemma remaining_fiber_le {Label : Type} [Fintype Label]
    {Register : QuantumAlg.Register}
    (state : ExecutionState Label Register) (read : Label → Bool) (incoming success : ℝ)
    (retained : state.mass = incoming)
    (lower : incoming * success ≤ state.effectWeight (flagEffect read true)) :
    state.effectWeight (flagEffect read false) ≤ (1 - success) * incoming := by
  have compare (value : Label) :
      flagEffect (Register := Register) read false value =
        (if ¬read value = true then Effect.one Register else Effect.zero Register) := by
    unfold flagEffect
    cases read value <;> rfl
  calc
    state.effectWeight (flagEffect read false) =
        state.effectWeight
          (fun value => if ¬read value = true then Effect.one Register else Effect.zero Register) :=
      congrArg state.effectWeight (funext compare)
    _ = incoming - state.effectWeight (flagEffect read true) :=
      (complement_weight state (fun value => read value = true)).trans
        (congrArg (fun mass => mass - state.effectWeight (flagEffect read true)) retained)
    _ ≤ (1 - success) * incoming := (sub_le_sub_left lower incoming).trans_eq (by ring)

private lemma bool_weight_sum (terms : Bool → ℝ) :
    (∑ value : Bool, terms value) = terms false + terms true := by
  rw [Fintype.sum_bool]
  exact add_comm _ _

/-- One actual paid round contracts the incoming unaccepted mass by the stated
conditional floor. -/
private lemma actualRound_failure_le {H : Type} [Fintype H]
    (state : State ctx R (model.HiddenState × H))
    (read : Store ctx → Bool) (attempt : Circuit model ctx ctx)
    (environment : model.Environment) (success : ℝ)
    (acceptedStable : ∀ entry,
      let passed := state.selectClassical (fun input => read input.1) true
      0 < ((attempt.execute environment R passed).block entry).mass → read entry.1 = true)
    (lower :
      let remaining := state.selectClassical (fun input => read input.1) false
      remaining.mass * success ≤
        (attempt.execute environment R remaining).effectWeight
          (fun entry => acceptedEffect read true entry.1)) :
    (attempt.execute environment R state).effectWeight
        (fun entry => acceptedEffect read false entry.1) ≤
      (1 - success) * state.effectWeight (fun entry => acceptedEffect read false entry.1) := by
  let observe (entry : Store ctx × (model.HiddenState × H)) := read entry.1
  let remaining := state.selectClassical observe false
  let passed := state.selectClassical observe true
  let after := attempt.execute environment R remaining
  let afterPassed := attempt.execute environment R passed
  let flag (entry : Store ctx × (model.HiddenState × (H × attempt.Path))) := read entry.1
  let failed := flagEffect (Register := ctx.register.prod R) flag false
  have paid := remaining_fiber_le after flag remaining.mass success
    (Circuit.execute_mass attempt environment R remaining) lower
  have previous : afterPassed.effectWeight failed = 0 :=
    acceptedFiber_failure_zero afterPassed read acceptedStable
  have mass : remaining.mass =
      state.effectWeight (fun entry => acceptedEffect read false entry.1) :=
    selected_mass state observe false
  let terms (value : Bool) :=
    (attempt.execute environment R (state.selectClassical observe value)).effectWeight failed
  have partition :
      (attempt.execute environment R state).effectWeight failed = ∑ value : Bool, terms value :=
    Circuit.effectWeight_execute_partition attempt environment state observe failed
  calc
    (attempt.execute environment R state).effectWeight failed =
        after.effectWeight failed + afterPassed.effectWeight failed :=
      partition.trans (bool_weight_sum terms)
    _ ≤ (1 - success) * state.effectWeight (fun entry => acceptedEffect read false entry.1) := by
      rw [previous, add_zero, ← mass]
      exact paid

/-- Every reached prefix keeps the stated support and contracts the same observation. -/
private lemma range_failure_le {H : Type} [Fintype H]
    (state : State ctx R (model.HiddenState × H))
    (invariant : ∀ {J : Type} [Fintype J], State ctx R (model.HiddenState × J) → Prop)
    (read : Store ctx → Bool) (count : Nat) (attempts : Fin count → Circuit model ctx ctx)
    (environment : model.Environment) (success : ℝ) (bounded : success ≤ 1)
    (supported : invariant state)
    (each : ∀ index {J : Type} [Fintype J] (before : State ctx R (model.HiddenState × J)),
      invariant before →
      let after := (attempts index).execute environment R before
      invariant after ∧
        after.effectWeight (fun entry => acceptedEffect read false entry.1) ≤
          (1 - success) * before.effectWeight (fun entry => acceptedEffect read false entry.1)) :
    ((Circuit.forRange count attempts).execute environment R state).effectWeight
        (fun entry => acceptedEffect read false entry.1) ≤
      (1 - success) ^ count *
        state.effectWeight (fun entry => acceptedEffect read false entry.1) := by
  induction count generalizing H with
  | zero =>
      rw [Circuit.forRange, Circuit.execute_id_mapClassical, pow_zero, one_mul,
        ExecutionState.effectWeight_mapClassical_decision]
  | succ count recurse =>
      let first := attempts 0
      let intermediate := first.execute environment R state
      have head := each 0 state supported
      have tail := recurse intermediate (fun index => attempts index.succ) head.1
        (fun index => each index.succ)
      rw [Circuit.forRange, Circuit.execute_seq, State.effectWeight_mapHistory]
      exact tail.trans ((mul_le_mul_of_nonneg_left head.2
        (pow_nonneg (sub_nonneg.mpr bounded) count)).trans_eq (by rw [← mul_assoc, ← pow_succ]))

/-- The same actual initialized circuit and indexed retries satisfy the geometric bound. -/
lemma paidRetries_failure_le {origin : RuntimeCtx model.kind} {H : Type} [Fintype H]
    (initial : State origin R (model.HiddenState × H)) (init : Circuit model origin ctx)
    (invariant : ∀ {J : Type} [Fintype J], State ctx R (model.HiddenState × J) → Prop)
    (read : Store ctx → Bool) (count : Nat) (attempts : Fin count → Circuit model ctx ctx)
    (environment : model.Environment) (success : ℝ) (bounded : success ≤ 1)
    (initialized : invariant (init.execute environment R initial))
    (preserved : ∀ index {J : Type} [Fintype J] (before : State ctx R (model.HiddenState × J)),
      invariant before → invariant ((attempts index).execute environment R before))
    (noRegression : ∀ index {J : Type} [Fintype J]
      (before : State ctx R (model.HiddenState × J)), invariant before → ∀ entry,
      let accepted := before.selectClassical (fun input => read input.1) true
      0 < (((attempts index).execute environment R accepted).block entry).mass →
        read entry.1 = true)
    (lower : ∀ index {J : Type} [Fintype J]
      (before : State ctx R (model.HiddenState × J)), invariant before →
      let remaining := before.selectClassical (fun input => read input.1) false
      remaining.mass * success ≤
        ((attempts index).execute environment R remaining).effectWeight
          (fun entry => acceptedEffect read true entry.1)) :
    ((init.seq (Circuit.forRange count attempts)).execute environment R initial).effectWeight
        (fun entry => acceptedEffect read false entry.1) ≤
      (1 - success) ^ count *
        (init.execute environment R initial).effectWeight
          (fun entry => acceptedEffect read false entry.1) := by
  rw [Circuit.execute_seq, State.effectWeight_mapHistory]
  apply range_failure_le _ invariant read count attempts environment success bounded initialized
  intro index History _ before supported
  exact ⟨preserved index before supported, actualRound_failure_le before read (attempts index)
    environment success (noRegression index before supported) (lower index before supported)⟩

end

end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
