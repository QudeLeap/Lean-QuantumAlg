/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Teleportation.Parallel.Native.Words
public import QuantumAlg.Core.Base.Accounting.Space
public import QuantumAlg.Core.Base.Accounting.ResourcePool
import all QuantumAlg.Algorithms.Teleportation.Parallel.Native.Words

/-!
# Independent limits for complete parallel teleportation

The event, resident-space, auxiliary-space and quantum-time formulas retain
their original definitions. The static limit counts the complete fixed
syntax separately from execution multiplicities and live storage.
-/

namespace QuantumAlg.QuantumTeleportation.Parallel.Resources

noncomputable section

open QuantumAlg.Execution Gate

/-- One original Alice block emits one CNOT and one Hadamard gate. -/
@[expose] public def aliceBudget : ResourcePool model :=
  ResourcePool.singleton (model := model) (.gate .cnot) +
    ResourcePool.singleton (model := model) (.gate .singleQubit)

/-- The actual stored pair selects at most two native one-qubit corrections. -/
@[expose] public def correctionBudget : ResourcePool model :=
  2 • ResourcePool.singleton (model := model) (.gate .singleQubit)

/-- Independent limit: n CNOTs, at most 3n one-qubit gates, and 2n actual measurements. -/
@[expose] public def eventBudget (count : Nat) : ResourcePool model :=
  count • aliceBudget + (count * 2) • ResourcePool.singleton (model := model) (.gate .singleQubit) +
    (count * 2) • ResourcePool.singleton (model := model) (.measurement (2 : ℕ+))

/-- All supplied quantum systems and actual result cells stay live. -/
@[expose] public def residentBudget (count : Nat) : SpacePool .quantum
  | .classicalBits => 2 * count
  | .quantumSystems dimension => if dimension = 2 then 3 * count else 0

/-- Supplied quantum systems are excluded; the real retained result cells are auxiliary. -/
@[expose] public def auxiliaryBudget (count : Nat) : SpacePool .quantum
  | .classicalBits => 2 * count
  | .quantumSystems _ => 0

/-- The empty bank has no gates; each nonempty bank has two sequential two-layer stages. -/
@[expose] public def timeBudget (count : Nat) : Nat := if count = 0 then 0 else 4


/-- Independent syntax limit for all original stages and the two complete fixed banks. -/
@[expose] public def staticBudget (count : Nat) : Nat := 21 * count + 10

end

end QuantumAlg.QuantumTeleportation.Parallel.Resources
