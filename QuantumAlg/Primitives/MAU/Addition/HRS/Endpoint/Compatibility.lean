/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.MAU.Addition.HRS.Endpoint.Contract
import all QuantumAlg.Primitives.MAU.Addition.HRS.Endpoint.Contract
import all QuantumAlg.Core.Execution.Owned.Borrowed.Qubits

/-! # Resource coordinates for the existing one-dirty constant-addition caller -/

namespace QuantumAlg.MAU.Addition.HRS

noncomputable section

open Execution.OwnedBorrowedQubits

/-- The independent resident budget counts the supplied word and the one borrowed qubit. -/
public lemma hrsOneDirty_resident_budget (width : Nat) (constant : Fin (2 ^ width)) :
    (problem width constant).resources.resident = space (width + 1) := by
  change SpacePool.ofCounts [(.quantumSystems 2, width + 1)] = space (width + 1)
  ext axis
  cases axis <;> simp [space, SpacePool.spacePool_apply_ofCounts]

/-- Only the supplied owned word contributes to the owned auxiliary budget. -/
public lemma hrsOneDirty_auxiliary_budget (width : Nat) (constant : Fin (2 ^ width)) :
    (problem width constant).resources.auxiliary = space width := by
  change SpacePool.ofCounts [(.quantumSystems 2, width)] = space width
  ext axis
  cases axis <;> simp [space, SpacePool.spacePool_apply_ofCounts]

end
end QuantumAlg.MAU.Addition.HRS
