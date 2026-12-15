/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Canonical

/-! # The exact algorithm run reads the result of its own complete circuit -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

universe u

private def runInputHistory {model : ExecutionModel} {inputCtx : RuntimeCtx model.kind}
    {Reference : Register} (input : OracleInput model.classicalOracles inputCtx Reference) :
    State inputCtx Reference (model.HiddenState × Store inputCtx) :=
  input.state.mapClassical (fun value => (value.1, (value.2, value.1)))

private lemma run_output_atom {model : ExecutionModel}
    {inputCtx outputCtx : RuntimeCtx model.kind} {shape : CShape}
    (algorithm : AlgorithmRun model inputCtx outputCtx shape) (environment : model.Environment)
    {Reference : Register} (input : OracleInput model.classicalOracles inputCtx Reference)
    (answer : shape.Value) (code : Circuit model inputCtx outputCtx)
    (coding : algorithm.code = code) (read : Store outputCtx → shape.Value)
    (reading : algorithm.output.eval = read) :
    algorithm.outputDistribution environment input answer =
      ENNReal.ofReal (observedCircuitMass environment Reference
        (runInputHistory (model := model) input) code read answer) := by
  rw [← coding, ← reading]
  unfold AlgorithmRun.outputDistribution AlgorithmRun.executionDistribution
  rw [← ExecutionState.toPMF_mapClassical]
  rfl

private lemma canonical_run_public_atom (geometry : Geometry)
    (G : Type u) [Group G] [Fintype G] (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (environment : (geometry.model G).Environment) {Reference : Register}
    (input : OracleInput (geometry.model G).classicalOracles (inputContext geometry G) Reference)
    (answer : CShape.Value (.option (.unsignedWord geometry.phaseWidth))) :
    (run geometry G fits).outputDistribution environment input answer =
      ENNReal.ofReal (observedCircuitMass environment Reference
        (runInputHistory (model := geometry.model G) input)
        (canonicalCircuit geometry G fits) (readFinal geometry G) answer) := by
  let algorithm := run geometry G fits
  let code := canonicalCircuit geometry G fits
  let read := readFinal geometry G
  have exactCode : algorithm.code = code := rfl
  have exactRead : algorithm.output.eval = read := rfl
  exact run_output_atom (model := geometry.model G) (inputCtx := inputContext geometry G)
    (outputCtx := resultContext geometry G) (shape := .option (.unsignedWord geometry.phaseWidth))
    algorithm environment (Reference := Reference) input answer code exactCode read exactRead

private lemma canonical_run_observed_atom (geometry : Geometry)
    (G : Type u) [Group G] [Fintype G] (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (environment : (geometry.model G).Environment) {Reference : Register}
    (input : OracleInput (geometry.model G).classicalOracles (inputContext geometry G) Reference)
    (answer : CShape.Value (.option (.unsignedWord geometry.phaseWidth))) :
    let state := runInputHistory (model := geometry.model G) input
    let stage := actualScope geometry G fits
    let entered := actualScopeInput geometry G environment Reference state
    (run geometry G fits).outputDistribution environment input answer =
      ENNReal.ofReal (observedExecutionMass environment Reference entered
        (ScopedRounds.program geometry G stage) (.storage stage.output.toCStorageRef) answer) := by
  let started := runInputHistory (model := geometry.model G) input
  have outer := canonical_run_public_atom geometry G fits environment input answer
  have terminal := canonical_execute_observation geometry G fits environment Reference
    (H := Store (inputContext geometry G)) started answer
  exact outer.trans (congrArg (fun mass : ℝ => ENNReal.ofReal mass) terminal)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
