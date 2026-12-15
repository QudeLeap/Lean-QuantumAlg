/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Algorithm.AlgorithmRun.Effect
import all QuantumAlg.Core.Execution.Instrument.Comparison.Range
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-! # An unchanged joint Store and output expression preserve the original-input relation -/

namespace QuantumAlg.AlgorithmRun

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- The complete original Store can be observed jointly with the same actual returned value. -/
lemma relationalDistribution_eq_of_sameStore {model : ExecutionModel}
    {pre post : RuntimeCtx model.kind} {shape : CShape} {leftAllocation rightAllocation : Bool}
    (first : AlgorithmRun model pre post shape leftAllocation)
    (second : AlgorithmRun model pre post shape rightAllocation)
    (environment : model.Environment)
    (same : Circuit.SameOutcomes environment (left := first.code) (right := second.code) (fun _ =>
      ()) (fun _ => ()))
    (output : first.output = second.output) {Reference : Register}
    (input : OracleInput model.classicalOracles pre Reference) :
    first.relationalDistribution environment input = second.relationalDistribution environment
      input := by
  ext value
  rw [relationalDistribution_apply_eq_effectWeight, relationalDistribution_apply_eq_effectWeight]
  let observe (store : Store post) (prior : Store pre) : Effect (post.register.prod Reference) :=
    if (prior, second.output.eval store) = value then Effect.one _ else Effect.zero _
  let entry : State pre Reference (model.HiddenState × Store pre) :=
    input.state.mapClassical (fun initial => (initial.1, (initial.2, initial.1)))
  have preserved := Circuit.SameOutcomes.effectWeight_store environment same Reference entry observe
  have observeRun {allocate : Bool} (run : AlgorithmRun model pre post shape allocate)
      (sameOutput : run.output = second.output) :
      (run.execute environment Reference input.state).effectWeight (fun record =>
        if (record.2.2.1, run.result record) = value then Effect.one _
        else Effect.zero _) =
      (run.code.execute environment Reference entry).effectWeight
        (fun record => observe record.1 record.2.2.1) := by
    have execution : run.execute environment Reference input.state =
        run.code.execute environment Reference entry := by
      unfold execute
      exact congrArg (run.code.execute environment Reference)
        (ExecutionState.executionState_mapClassical_congr input.state rfl)
    rw [execution]
    apply congrArg (run.code.execute environment Reference entry).effectWeight
    funext record
    unfold result observe
    -- Only the nominal equality decision at the observation boundary may differ.
    conv_lhs => rw [sameOutput]
  exact congrArg ENNReal.ofReal ((observeRun first output).trans (preserved.trans
    (observeRun second rfl).symm))

end

end QuantumAlg.AlgorithmRun
