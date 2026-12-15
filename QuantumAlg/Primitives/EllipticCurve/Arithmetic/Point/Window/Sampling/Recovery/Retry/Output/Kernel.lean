/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry
import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Core.Execution.Interpret
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Prefix

/-! # The geometric bound for a fixed paid retry on every supported prefix -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution Sampling.Recovery

private def supportedGain {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {R : Register} {H : Type} [Fintype H]
    (environment : model.Environment) (read : Store ctx → Bool)
    (code : Circuit model ctx ctx) (success : ℝ)
    (before : State ctx R (model.HiddenState × H)) : Prop :=
  let remaining := before.selectClassical (fun original => read original.1) false
  remaining.mass * success ≤ (code.execute environment R remaining).effectWeight
    (fun entry => acceptedEffect read true entry.1)

private def supportedRejectedMass {model : ExecutionModel}
    {origin ctx : RuntimeCtx model.kind} {R : Register} {H : Type} [Fintype H]
    (initial : State origin R (model.HiddenState × H)) (first : Circuit model origin ctx)
    (later : Circuit model ctx ctx) (environment : model.Environment)
    (read : Store ctx → Bool) (laterCount : Nat) : ℝ :=
  ((first.seq (Circuit.forRange laterCount fun _ => later)).execute environment R
    initial).effectWeight (fun entry => acceptedEffect read false entry.1)

private abbrev PrefixInvariant {model : ExecutionModel}
    (ctx : RuntimeCtx model.kind) (R : Register) :=
  ∀ {H : Type} [Fintype H], State ctx R (model.HiddenState × H) → Prop

private structure SupportedRetryRounds {model : ExecutionModel}
    {origin ctx : RuntimeCtx model.kind} {R : Register}
    {H : Type} [Fintype H] (initial : State origin R (model.HiddenState × H))
    (first : Circuit model origin ctx) (later : Circuit model ctx ctx)
    (environment : model.Environment) (read : Store ctx → Bool) (success : ℝ)
    (invariant : PrefixInvariant (model := model) ctx R) : Prop where
  initialized : invariant (first.execute environment R initial)
  firstFailure : (first.execute environment R initial).effectWeight
    (fun entry => acceptedEffect read false entry.1) ≤ 1 - success
  preserved : ∀ {History : Type} [Fintype History]
    (before : State ctx R (model.HiddenState × History)), invariant before →
    invariant (later.execute environment R before)
  gain : ∀ {History : Type} [Fintype History]
    (before : State ctx R (model.HiddenState × History)), invariant before →
    supportedGain environment read later success before

private def KeepsAccepted {model : ExecutionModel} {ctx : RuntimeCtx model.kind} (R : Register)
    (later : Circuit model ctx ctx) (environment : model.Environment) (read : Store ctx → Bool) :
    Prop :=
  ∀ {History : Type} [Fintype History] (before : State ctx R (model.HiddenState × History)),
    let accepted := before.selectClassical (fun original => read original.1) true
    ∀ returned, 0 < ((later.execute environment R accepted).block returned).mass →
      read returned.1 = true

private lemma first_failure_then_retries {rejected first success : ℝ} (laterCount : Nat)
    (bounded : success ≤ 1) (initial : first ≤ 1 - success)
    (retries : rejected ≤ (1 - success) ^ laterCount * first) :
    rejected ≤ (1 - success) ^ (laterCount + 1) := by
  rw [pow_succ]
  exact retries.trans (mul_le_mul_of_nonneg_left initial (pow_nonneg (sub_nonneg.mpr bounded) _))

private lemma rejected_after_supported_rounds {model : ExecutionModel}
    {origin ctx : RuntimeCtx model.kind} {R : Register}
    {H : Type} [Fintype H] (initial : State origin R (model.HiddenState × H))
    (first : Circuit model origin ctx) (later : Circuit model ctx ctx)
    (environment : model.Environment) (read : Store ctx → Bool) (success : ℝ)
    (invariant : PrefixInvariant (model := model) ctx R) (laterCount : Nat)
    (supported : SupportedRetryRounds initial first later environment read success invariant)
    (bounded : success ≤ 1)
    (sticky : KeepsAccepted R later environment read) :
    supportedRejectedMass initial first later environment read laterCount ≤
      (1 - success) ^ (laterCount + 1) := by
  let repeats : Fin laterCount → Circuit model ctx ctx := fun _ => later
  have initials : invariant (first.execute environment R initial) := supported.initialized
  have invariantStep (i : Fin laterCount) {J : Type} [Fintype J]
      (before : State ctx R (model.HiddenState × J)) (legal : invariant before) :
      invariant ((repeats i).execute environment R before) :=
    supported.preserved before legal
  have stableStep (i : Fin laterCount) : KeepsAccepted R (repeats i) environment read := sticky
  have improveStep (i : Fin laterCount) {J : Type} [Fintype J]
      (before : State ctx R (model.HiddenState × J)) (legal : invariant before) :
      supportedGain environment read (repeats i) success before := supported.gain before legal
  have estimate :
      supportedRejectedMass initial first later environment read laterCount ≤
        (1 - success) ^ laterCount *
          (first.execute environment R initial).effectWeight
            (fun entry => acceptedEffect read false entry.1) := by
    exact @paidRetries_failure_le model ctx R origin H _ initial first invariant read
      laterCount repeats environment success bounded initials invariantStep
      (by
        intro index _ _ before _
        exact stableStep index before) improveStep
  exact first_failure_then_retries laterCount bounded supported.firstFailure estimate

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
