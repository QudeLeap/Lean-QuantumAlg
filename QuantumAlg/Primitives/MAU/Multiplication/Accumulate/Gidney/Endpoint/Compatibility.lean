/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.MAU.Multiplication.Accumulate.Gidney.Endpoint.Contract
import all QuantumAlg.Primitives.MAU.Multiplication.Accumulate.Gidney.Endpoint.Contract

/-! # The original multiply-accumulate resource projection -/

namespace QuantumAlg.MAU.Multiplication.Accumulate.Gidney

noncomputable section

open Execution.OwnedQubits

/-- The independent resident budget contains exactly the two supplied words. -/
public lemma gidneyAccumulate_resident_budget (width : Nat)
    (modulus : Fin (2 ^ width + 1)) (coefficient : Nat) :
    (problem width modulus coefficient).resources.resident = space (2 * width) := by
  change SpacePool.ofCounts [(.quantumSystems 2, 2 * width)] = space (2 * width)
  ext axis
  cases axis <;> simp [space, SpacePool.spacePool_apply_ofCounts]

end

end QuantumAlg.MAU.Multiplication.Accumulate.Gidney
