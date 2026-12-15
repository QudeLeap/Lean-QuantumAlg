/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Probability
import all QuantumAlg.Core.Execution.Circuit.Effect
import all QuantumAlg.Core.Base.Gate.Effect.Bounds
import all QuantumAlg.Core.Algorithm.AlgorithmRun.Prefix
import all QuantumAlg.Core.Execution.Input.Successor.Sequence

/-! # Selecting the paid continuation on positive preparation records -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution

local instance {α : Type} : DecidableEq α := Classical.decEq α

private lemma supported_effect_weight {C : Type} [Fintype C] {R : Register}
    (state : ExecutionState C R) (first second : C → Effect R)
    (same : ∀ entry, 0 < (state.block entry).mass → first entry = second entry) :
    state.effectWeight first = state.effectWeight second := by
  unfold ExecutionState.effectWeight
  apply Finset.sum_congr rfl
  intro entry _
  by_cases live : 0 < (state.block entry).mass
  · rw [same entry live]
  · have zero (effect : Effect R) : effect.weight (state.block entry) = 0 :=
      le_antisymm ((effect.weight_le_mass _).trans (le_of_not_gt live)) (effect.weight_nonneg _)
    rw [zero, zero]

private lemma supported_branch_weight {model : ExecutionModel}
    {pre post : RuntimeCtx model.kind} (flag : CInputRef pre .bit)
    (small large : Circuit model pre post) (environment : model.Environment)
    {R : Register} {History : Type} [Fintype History]
    (state : State pre R (model.HiddenState × History)) (choice : Bool)
    (active : ∀ entry, 0 < (state.block entry).mass → (entry.1.read flag).toBool = choice)
    (effect : Store post → Effect (post.register.prod R)) :
    ((Circuit.ifBit flag small large).execute environment R state).effectWeight
        (fun entry => effect entry.1) =
      ((if choice then small else large).execute environment R state).effectWeight
        (fun entry => effect entry.1) := by
  rw [Circuit.effectWeight_execute, Circuit.effectWeight_execute]
  apply supported_effect_weight
  intro entry live
  cases choice <;> simp only [Circuit.effectPullback, Circuit.conditionalEffectPullback,
    active entry live] <;> rfl

private lemma supported_branch_output {model : ExecutionModel}
    {pre mid post : RuntimeCtx model.kind} {shape : CShape}
    (steps : Circuit model pre mid) (flag : CInputRef mid .bit)
    (small large : Circuit model mid post) (read : CInputRef post shape)
    (environment : model.Environment) {R : Register}
    (input : OracleInput model.classicalOracles pre R) (choice : Bool)
    (active : ∀ entry,
      0 < ((steps.execute environment R (State.skip input.state)).block entry).mass →
        (entry.1.read flag).toBool = choice) :
    let actual : AlgorithmRun model pre post shape :=
      ⟨steps.seq (.ifBit flag small large), Output.all _ (.read read)⟩
    let selected : AlgorithmRun model pre post shape :=
      ⟨steps.seq (if choice then small else large), Output.all _ (.read read)⟩
    actual.outputDistribution environment input =
      selected.outputDistribution environment input := by
  intro actual selected
  apply PMF.ext
  intro value
  refine (read_result_after_prefix steps (.ifBit flag small large) read value
    environment input).trans ?_
  refine Eq.trans ?_ (read_result_after_prefix steps (if choice then small else large) read
    value environment input).symm
  exact congrArg ENNReal.ofReal (supported_branch_weight flag small large environment
    (steps.execute environment R (State.skip input.state)) choice active
    (fun store => if store.read read = value then Effect.one _ else Effect.zero _))

private lemma measured_output_prefix {model : ExecutionModel}
    {pre tested loaded done saved post : RuntimeCtx model.kind} {shape : CShape}
    (steps : Circuit model pre tested) (load : Circuit model tested loaded)
    (windows : Circuit model loaded done) (check : Circuit model done saved)
    (retry : Circuit model saved saved) (finish : Circuit model saved post)
    (read : CInputRef post shape) (environment : model.Environment)
    {R : Register} (input : OracleInput model.classicalOracles pre R) :
    let output := Output.all _ (.read read)
    let selected : AlgorithmRun model pre post shape :=
      ⟨steps.seq ((((load.seq windows).seq check).seq retry).seq finish), output⟩
    let original : AlgorithmRun model pre post shape :=
      ⟨((((steps.seq load).seq windows).seq check).seq retry).seq finish, output⟩
    selected.outputDistribution environment input = original.outputDistribution environment input :=
  by
    dsimp only
    rw [AlgorithmRun.outputDistribution_eq_nextInput_readout,
      AlgorithmRun.outputDistribution_eq_nextInput_readout]
    simp only [Circuit.nextInput_seq]

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
