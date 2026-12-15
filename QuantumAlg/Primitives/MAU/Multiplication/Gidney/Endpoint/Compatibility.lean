/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.MAU.Multiplication.Gidney.Endpoint.Contract
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Endpoint.Contract

/-! # The original prepared multiplier's public projections -/

namespace QuantumAlg.MAU.Multiplication.Gidney

noncomputable section

open Execution.OwnedQubits

/-- The public problem includes its complete joint-state requirement. -/
public lemma gidneyUnitMultiplication_stateRequirement_count (width : Nat)
    (modulus : Fin (2 ^ width + 1)) (positive : 0 < modulus.val)
    (coefficient : (ZMod modulus.val)ˣ) (environment : model.Environment)
    (witness : (problem width modulus positive coefficient).Witness) :
    ((problem width modulus positive coefficient).states environment witness).length = 1 := (rfl)

/-- The independent resident budget includes the source and its internally prepared auxiliary. -/
public lemma gidneyUnitMultiplication_resident_budget (width : Nat)
    (modulus : Fin (2 ^ width + 1)) (positive : 0 < modulus.val)
    (coefficient : (ZMod modulus.val)ˣ) :
    (problem width modulus positive coefficient).resources.resident = space (2 * width) := by
  change SpacePool.ofCounts [(.quantumSystems 2, 2 * width)] = space (2 * width)
  ext axis
  cases axis <;> simp [space, SpacePool.spacePool_apply_ofCounts]

end

end QuantumAlg.MAU.Multiplication.Gidney
