/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Output
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Success.Body

/-! # Observing the result of a typed runtime scope -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

universe u

private lemma programOutput_observed_atom {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {Reference : Register} {H : Type} [Fintype H] {shape : CShape}
    (environment : model.Environment) (state : State ctx Reference (model.HiddenState × H))
    (normal : state.IsNormalized) (code : Circuit model ctx ctx)
    (read : CInputRef ctx shape) (answer : shape.Value) :
    programOutput environment state normal (fun store => store.read read) code answer =
      ENNReal.ofReal (observedExecutionMass environment Reference state code read answer) := by
  let finished := code.execute environment Reference state
  let finishedNormal := (code.execute_mass environment Reference state).trans normal
  let output (row : Store ctx × (model.HiddenState × (H × code.Path))) := row.1.read read
  have mapped := ExecutionState.toPMF_mapClassical finished finishedNormal output
  exact congrArg (fun law : PMF shape.Value => law answer) mapped.symm

private def scopedOutputLaw (geometry : Geometry) (G : Type u) [Group G] [Fintype G]
    {ctx : RuntimeCtx .quantum} (scope : ScopedRounds geometry G ctx)
    (environment : (geometry.model G).Environment) {Reference : Register}
    {H : Type} [Fintype H] (state : State ctx Reference ((geometry.model G).HiddenState × H))
    (normal : state.IsNormalized) :
    PMF (CShape.Value (.option (.unsignedWord geometry.phaseWidth))) :=
  programOutput environment state normal
    (fun store => store.read (.storage scope.output.toCStorageRef))
    (ScopedRounds.program geometry G scope)

private def scopedOutputMass (geometry : Geometry) (G : Type u) [Group G] [Fintype G]
    {ctx : RuntimeCtx .quantum} (scope : ScopedRounds geometry G ctx)
    (environment : (geometry.model G).Environment) {Reference : Register}
    {H : Type} [Fintype H] (state : State ctx Reference ((geometry.model G).HiddenState × H))
    (answer : CShape.Value (.option (.unsignedWord geometry.phaseWidth))) : ENNReal :=
  ENNReal.ofReal (observedExecutionMass environment Reference state
    (ScopedRounds.program geometry G scope) (.storage scope.output.toCStorageRef) answer)

private lemma scopedOutput_bound (geometry : Geometry) (G : Type u) [Group G] [Fintype G]
    {ctx : RuntimeCtx .quantum} (scope : ScopedRounds geometry G ctx)
    (environment : (geometry.model G).Environment) {Reference : Register}
    {H : Type} [Fintype H] (state : State ctx Reference ((geometry.model G).HiddenState × H))
    (normal : state.IsNormalized)
    (answer : CShape.Value (.option (.unsignedWord geometry.phaseWidth)))
    {lower : ENNReal} (bounded : lower ≤ scopedOutputLaw geometry G scope environment state normal
      answer) : lower ≤ scopedOutputMass geometry G scope environment state answer := by
  have atom := programOutput_observed_atom (model := geometry.model G) (ctx := ctx)
    (Reference := Reference) (H := H) (shape := .option (.unsignedWord geometry.phaseWidth))
    environment state normal (ScopedRounds.program geometry G scope)
    (.storage scope.output.toCStorageRef) answer
  exact bounded.trans_eq atom

private lemma canonical_run_scoped_mass (geometry : Geometry)
    (G : Type u) [Group G] [Fintype G] (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (environment : (geometry.model G).Environment) {Reference : Register}
    (input : OracleInput (geometry.model G).classicalOracles (inputContext geometry G) Reference)
    (answer : CShape.Value (.option (.unsignedWord geometry.phaseWidth))) :
    (run geometry G fits).outputDistribution environment input answer =
      scopedOutputMass geometry G (actualScope geometry G fits) environment
        (actualScopeInput geometry G environment Reference
          (runInputHistory (model := geometry.model G) input)) answer :=
  canonical_run_observed_atom geometry G fits environment input answer

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
