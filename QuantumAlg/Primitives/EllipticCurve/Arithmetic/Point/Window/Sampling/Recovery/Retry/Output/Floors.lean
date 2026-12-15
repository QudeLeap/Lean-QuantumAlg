/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Kernel
import all QuantumAlg.Core.Execution.Interpret
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Accepted

/-! # Bind actual initial and rejected-fiber acceptance to the retry law -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution Sampling.Recovery ClassicalRoutines.EllipticCurve

private lemma first_round_failure_of_success {model : ExecutionModel}
    {base ctx : RuntimeCtx model.kind} {R : Register} {H : Type} [Fintype H]
    (initial : State base R (model.HiddenState × H))
    (normalized : initial.mass = 1)
    (first : Circuit model base ctx) (environment : model.Environment)
    (decision : Store ctx → Bool) (floor : ℝ)
    (success : floor ≤ (first.execute environment R initial).effectWeight
      (fun entry => acceptedEffect decision true entry.1)) :
    (first.execute environment R initial).effectWeight
      (fun entry => acceptedEffect decision false entry.1) ≤ 1 - floor := by
  let actual := first.execute environment R initial
  have mass : actual.mass = 1 := (first.execute_mass environment R initial).trans normalized
  have lower : (1 : ℝ) * floor ≤ actual.effectWeight
      (flagEffect (fun entry => decision entry.1) true) :=
    (one_mul floor).le.trans success
  exact (remaining_fiber_le actual (fun entry => decision entry.1) 1 floor mass lower).trans_eq
    (mul_one (1 - floor))

private lemma retry_gain_on_pending {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {R : Register} {H : Type} [Fintype H]
    (environment : model.Environment) (flag : CInputRef ctx .bit)
    (pending : Circuit model ctx ctx) (before : State ctx R (model.HiddenState × H))
    (floor : ℝ)
    (gain :
      let read := fun store : Store ctx => (store.read flag).toBool
      let failed := before.selectClassical (fun entry => read entry.1) false
      failed.mass * floor ≤ (pending.execute environment R failed).effectWeight
        (fun entry => acceptedEffect read true entry.1)) :
    supportedGain environment (fun store => (store.read flag).toBool)
      (.ifBit flag (.id ctx) pending) floor before := by
  let read := fun store : Store ctx => (store.read flag).toBool
  let positive := acceptedEffect (R := R) read true
  exact gain.trans (Circuit.retry_false_effect environment flag pending before positive).symm.le

attribute [local irreducible] Circuit.execute Circuit.pathFintype

/-- Verified opening and pending floors suffice on any supported prefix. Distinct attempts
may have different path spaces, hidden histories and incoming branch weights. -/
private lemma assemble_selected_round_floors
    {model : ExecutionModel} {origin ctx : RuntimeCtx model.kind}
    {R : Register} {H : Type} [Fintype H]
    (initial : State origin R (model.HiddenState × H))
    (first : Circuit model origin ctx) (paid : Circuit model ctx ctx)
    (environment : model.Environment) (flag : CInputRef ctx .bit)
    (invariant : PrefixInvariant (model := model) ctx R)
    (laterCount : Nat) (floor : ℝ) (bounded : floor ≤ 1)
    (normal : initial.mass = 1)
    (initialized : invariant (first.execute environment R initial))
    (preserves : ∀ {J : Type} [Fintype J]
      (before : State ctx R (model.HiddenState × J)), invariant before →
      invariant ((Circuit.ifBit flag (.id ctx) paid).execute environment R before))
    (opening : floor ≤ (first.execute environment R initial).effectWeight
      (fun entry => acceptedEffect (fun store => (store.read flag).toBool) true entry.1))
    (pending : ∀ {J : Type} [Fintype J] (before : State ctx R (model.HiddenState × J)),
      invariant before →
      let read := fun store : Store ctx => (store.read flag).toBool
      let rejected := before.selectClassical (fun entry => read entry.1) false
      rejected.mass * floor ≤ (paid.execute environment R rejected).effectWeight
        (fun entry => acceptedEffect read true entry.1)) :
    supportedRejectedMass initial first (.ifBit flag (.id _) paid) environment
      (fun store => (store.read flag).toBool) laterCount ≤ (1 - floor) ^ (laterCount + 1) := by
  let later : Circuit model ctx ctx := .ifBit flag (.id ctx) paid
  let read : Store ctx → Bool := fun store => (store.read flag).toBool
  let failure := @first_round_failure_of_success model origin ctx R H _ initial normal
    first environment read floor opening
  let improve {J : Type} [Fintype J] (state : State ctx R (model.HiddenState × J))
      (legal : invariant state) :=
    @retry_gain_on_pending model ctx R J _ environment flag paid state floor (pending state legal)
  let certified := @SupportedRetryRounds.mk model origin ctx R H _ initial first later
    environment read floor invariant initialized failure preserves improve
  let sticky : KeepsAccepted R later environment read :=
    fun before => Circuit.retry_accepted_stable environment flag paid before
  exact rejected_after_supported_rounds initial first later environment read floor invariant
    laterCount certified bounded sticky

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
