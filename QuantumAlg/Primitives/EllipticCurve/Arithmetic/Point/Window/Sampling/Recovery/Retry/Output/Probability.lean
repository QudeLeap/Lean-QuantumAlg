/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Cleanup
import all QuantumAlg.Core.Algorithm.AlgorithmRun.Effect.Store

/-! # The declared output distribution of the actual reused quantum bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve Sampling.Recovery
open ClassicalRoutines.EllipticCurve.CandidateCheck.Native

local instance {A : Type} : DecidableEq A := Classical.decEq A

private lemma read_result_after_prefix
    {model : ExecutionModel} {pre middle final : RuntimeCtx model.kind} {shape : CShape}
    (attempt : Circuit model pre middle) (tail : Circuit model middle final)
    (read : CInputRef final shape) (value : shape.Value)
    (environment : model.Environment) {R : Register}
    (input : OracleInput model.classicalOracles pre R) :
    let actual : AlgorithmRun model pre final shape :=
      ⟨attempt.seq tail, Output.all final (.read read)⟩
    let initial := State.skip input.state
    actual.outputDistribution environment input value =
      ENNReal.ofReal ((tail.execute environment R
        (attempt.execute environment R initial)).effectWeight
        (fun entry => if entry.1.read read = value then Effect.one _ else Effect.zero _)) := by
  let actual : AlgorithmRun model pre final shape :=
    ⟨attempt.seq tail, Output.all final (.read read)⟩
  let initial : State pre R (model.HiddenState × Unit) := State.skip input.state
  let effect (store : Store final) : Effect (final.register.prod R) :=
    if store.read read = value then Effect.one _ else Effect.zero _
  have skipped := AlgorithmRun.storedEffectWeight_eq_code_skip actual environment input effect
  have after := storedWeight_seq (environment := environment) attempt tail initial effect
  exact (AlgorithmRun.outputDistribution_apply_eq_effectWeight actual environment input value).trans
    (congrArg ENNReal.ofReal (skipped.trans after))

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = [])
  (params : Arithmetic.Sparse.Parameters) (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params) {services : ClassicalOracleModel}
  (environment : (StoredWordInput.model services).Environment) {R : Register}
  (source : CInputRef base (Input.shape capacity scalarWidth))
  (input : OracleInput services base R)

private abbrev initialRetryState : State base R (services.HiddenState × Unit) :=
  State.skip input.state

private abbrev CurrentRetryContext := RetryContext base capacity scalarWidth empty

private def actualRetryAttempts (laterCount : Nat) :
    Circuit (StoredWordInput.model services) base
      (CurrentRetryContext base capacity scalarWidth empty) :=
  sparseVerifiedRetries base capacity scalarWidth empty params within odd nontrivial
    services source laterCount

private def actualRetryTail :
    Circuit (StoredWordInput.model services) (CurrentRetryContext base capacity scalarWidth empty)
      (retryOutputContext (CurrentRetryContext base capacity scalarWidth empty) scalarWidth) :=
  (fullBankReset (Factory.Prepared.layout capacity)
    (retryPhysicalWires base capacity scalarWidth empty)
      (retryResetResult base capacity scalarWidth empty) services).seq
    (packCheckedOutput services (retryVerification base capacity scalarWidth empty))

private abbrev actualRetryRead :
    CInputRef (retryOutputContext (CurrentRetryContext base capacity scalarWidth empty) scalarWidth)
      (retryOutputShape scalarWidth) :=
  checkedOutputRead

private lemma actualRetryDeclared (laterCount : Nat) :
    sparsePositiveRetryRun base capacity scalarWidth empty params within odd nontrivial
      services source laterCount =
    ⟨(actualRetryAttempts base capacity scalarWidth empty params within odd nontrivial
        source laterCount).seq (actualRetryTail base capacity scalarWidth empty),
      Output.all _ (.read (actualRetryRead base capacity scalarWidth empty))⟩ :=
  rfl

private def rejectedWeight {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {R : Register} {H : Type} [Fintype H] (latch : CInputRef ctx .bit)
    (state : State ctx R (model.HiddenState × H)) : ℝ :=
  state.effectWeight (fun entry =>
    if (entry.1.read latch).toBool = false then Effect.one _ else Effect.zero _)

private def noneProbability {model : ExecutionModel} {pre final : RuntimeCtx model.kind}
    {shape : CShape} (run : AlgorithmRun model pre final (.option shape))
    (environment : model.Environment) {R : Register}
    (input : OracleInput model.classicalOracles pre R) : ENNReal :=
  run.outputDistribution environment input .optionNone

private lemma actualRetryTail_rejected_weight {H : Type} [Fintype H]
    (state : State (CurrentRetryContext base capacity scalarWidth empty) R
      (services.HiddenState × H)) :
    ((actualRetryTail base capacity scalarWidth empty (services := services)).execute
        environment R state).effectWeight (fun entry =>
      if entry.1.read (actualRetryRead base capacity scalarWidth empty) = .optionNone then
        Effect.one _ else Effect.zero _) =
      rejectedWeight (model := StoredWordInput.model services)
        (retryAccepted base capacity scalarWidth empty) state :=
  cleanup_pack_none_weight (Factory.Prepared.layout capacity)
    (retryPhysicalWires base capacity scalarWidth empty)
    (retryResetResult base capacity scalarWidth empty)
    (retryVerification base capacity scalarWidth empty) environment state

private def attemptedFailure (laterCount : Nat) : ℝ :=
  let attempt : Circuit (StoredWordInput.model services) base
      (CurrentRetryContext base capacity scalarWidth empty) :=
    actualRetryAttempts base capacity scalarWidth empty params within odd nontrivial
      source laterCount
  rejectedWeight (model := StoredWordInput.model services)
    (retryAccepted base capacity scalarWidth empty)
    (attempt.execute environment R (initialRetryState base input))

/-- Positive actual runs report an empty result with exactly the remaining failure mass. -/
private lemma sparsePositiveRetryRun_none_mass (laterCount : Nat) :
    noneProbability (sparsePositiveRetryRun base capacity scalarWidth empty params within odd
      nontrivial services source laterCount) environment input =
    ENNReal.ofReal (attemptedFailure base capacity scalarWidth empty params within odd
      nontrivial environment source input laterCount) := by
  let attempt := actualRetryAttempts base capacity scalarWidth empty params within odd
    nontrivial source (services := services) laterCount
  let tail := actualRetryTail base capacity scalarWidth empty (services := services)
  let read := actualRetryRead base capacity scalarWidth empty
  let initial := initialRetryState base input
  have declared := congrArg (fun run => noneProbability run environment input)
    (actualRetryDeclared base capacity scalarWidth empty params within odd nontrivial
      source (services := services) laterCount)
  have observed := read_result_after_prefix attempt tail read .optionNone environment input
  have cleanup := actualRetryTail_rejected_weight base capacity scalarWidth empty environment
    (attempt.execute environment R initial)
  exact declared.trans (observed.trans (congrArg ENNReal.ofReal cleanup))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
