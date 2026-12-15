/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.OrderFinding.General.NativeEndpoint.Endpoint.Contract
import all QuantumAlg.Algorithms.OrderFinding.General.NativeEndpoint.Endpoint.Contract
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Endpoint

/-! # Public compatibility facts for the original borrowed inputs -/

namespace QuantumAlg.OrderFinding.ShorSourceJoint.SourceNativeEndpoint

noncomputable section

/-- Source validity binds the granted query to both actual words and keeps the width window. -/
public lemma problem_valid_source {N x order t width : Nat}
    (source : OrderFinding.Input N x order)
    (access : ModExpOracleAccess N x t width)
    (state : ExecutionState (Execution.Store (SourceRuntimeEndpoint.inputContext width))
      (SourceRuntimeEndpoint.inputContext width).register) :
    (problem (modulusSpec source access) x t).valid
        (Sampling.Native.environment access) order state ↔
      SourceRuntimeEndpoint.SourceInputs source access state ∧
        0 < t ∧ N ^ 2 ≤ 2 ^ t ∧ 2 ^ t < 2 * N ^ 2 := by
  constructor
  · rintro ⟨_source, _same, input, window⟩
    exact ⟨input, window⟩
  · rintro ⟨input, window⟩
    exact ⟨source, rfl, input, window⟩

/-- The same execution satisfies the original source requirements and the literal ledger. -/
public lemma algorithm_solves {width : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width) (x t : Nat) :
    Algorithm.Solves (algorithm spec t) (problem spec x t) :=
  (congrArg (Algorithm.Solves (algorithm spec t)) (literal_matches_runtime spec x t)).mpr
    (SourceRuntimeEndpoint.algorithm_solves spec x t)

end

end QuantumAlg.OrderFinding.ShorSourceJoint.SourceNativeEndpoint
