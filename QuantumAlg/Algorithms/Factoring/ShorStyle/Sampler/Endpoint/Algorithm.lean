/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Util.PMF.Uniform
public import QuantumAlg.Core.Algorithm
public import QuantumAlg.Components.Classical.Model.BitWord.Selection
public import QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained
public import QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.Output
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Data.Nat.Log
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.Success
import all QuantumAlg.Core.Algorithm.Problem

/-! # Executable retained residue sampler and its output laws -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Retained

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]

/-- Execute the actual retained sampler and read its complete live-key Output. -/
public def algorithm (ctx : RuntimeCtx model.kind) (N : Nat) :
    Algorithm model ctx (context ctx N) (outputShape N) where
  run := run (model := model) ctx N

/-- The complete manifest lists every actual final live key. -/
public lemma samplerNative_output_listing (ctx : RuntimeCtx model.kind) (N : Nat) :
    (algorithm (model := model) ctx N).run.output.listing = (context ctx N).keys := (rfl)

omit [BitWord.Selected model] in
/-- Classical retention preserves every actual incoming quantum wire and its dimension. -/
public lemma samplerNative_quantumWires {kind : ProblemKind} (ctx : RuntimeCtx kind) (N : Nat) :
    (context ctx N).quantumWires = ctx.quantumWires := (rfl)

/-- The actual public algorithm has the exact original independent source distribution. -/
public lemma samplerNative_outputDistribution (ctx : RuntimeCtx model.kind) (N : Nat)
    (nontrivial : 1 < N) {Reference : Register}
        (input : Execution.OracleInput model.classicalOracles ctx Reference) :
    (algorithm (model := model) ctx N).outputDistribution environment input =
      (finiteUniformPMF (Fin (2 ^ residueSamplingBits N))).map
        (outputValue ⟨nontrivial⟩) :=
  samplerRetained_run_outputDistribution ctx ⟨nontrivial⟩ input

end

end QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Retained
