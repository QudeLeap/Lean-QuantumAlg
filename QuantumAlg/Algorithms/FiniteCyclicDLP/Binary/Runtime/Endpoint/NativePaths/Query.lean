/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.NativePaths

/-! # Exact query count on all supported paths of the actual borrowed-input execution -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

private def SupportedPathCount {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    {shape : CShape} (program : AlgorithmRun model pre post shape)
    (environment : model.Environment) {Reference : Register}
    (input : OracleInput model.classicalOracles pre Reference)
    (event : Resource.Event model) (count : Nat) : Prop :=
  ∀ row, 0 < ((program.execute environment Reference input.state).block row).mass →
    ResourcePool.count event (program.code.resourcePool row.2.2.2) = count

universe u

private lemma supportedPathCount_of_envelope {G : Type u} [Group G] [Fintype G]
    (source : KnownOrderProblem G) {pre post : RuntimeCtx .quantum} {shape : CShape}
    (program : AlgorithmRun ((Geometry.ofProblem source).model G) pre post shape)
    (interpretation : ((Geometry.ofProblem source).model G).Environment)
    {Reference : Register}
    (input : OracleInput ((Geometry.ofProblem source).model G).classicalOracles pre Reference)
    (used attempts duration : Nat)
    (native : ∀ row, 0 < ((program.execute interpretation Reference input.state).block row).mass →
      NativePathEnvelope source program.code row.2.2.2 used attempts duration) :
    SupportedPathCount program interpretation input (.oracle .ux) used := by
  intro row live
  exact (native row live).query

private lemma source_run_exact_query {G : Type u} [Group G] [Fintype G]
    (source : KnownOrderProblem G)
    (fits : (Geometry.ofProblem source).orderWidth + 1 ≤ (Geometry.ofProblem source).phaseWidth)
    {Reference : Register}
    (input : OracleInput ((Geometry.ofProblem source).model G).classicalOracles
      (inputContext (Geometry.ofProblem source) G) Reference)
    (admitted : InputAdmitted (Geometry.ofProblem source) source (proofEnvironment source)
      input.caller.localState) :
    SupportedPathCount (run (Geometry.ofProblem source) G fits) (proofEnvironment source) input
      (.oracle .ux) (executedCount source) :=
  supportedPathCount_of_envelope source (run (Geometry.ofProblem source) G fits)
    (proofEnvironment source) input (executedCount source) (executedCount source)
    (executedCount source * nativeTimeRound (Binary.groupWidth source) (OrderPreparation.width
      source)) (run_exactNative_paths source fits input admitted)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
