/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Endpoint.Contract
public import QuantumAlg.Core.Base.Accounting.Context
public import Mathlib.Data.Nat.Log
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Endpoint.Contract
import all QuantumAlg.Core.Base.Accounting.Space
import all QuantumAlg.Core.Algorithm.Problem

/-! # The literal retained sampler space bound -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Retained

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model]

/-- The independent resident allowance includes all live caller entries and classical work. -/
public lemma samplerNative_resident_budget (ctx : RuntimeCtx model.kind) (N : Nat)
    (nontrivial : 1 < N) :
    (problem (model := model) ctx N nontrivial).resources.resident .classicalBits =
      ctx.residentSpace .classicalBits + (27 * Nat.clog 2 N + 15) := by
  simp [problem, SpacePool.spacePool_apply_ofCounts]

end

end QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Retained
