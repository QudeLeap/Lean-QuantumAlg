/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Factoring.RSA
public import QuantumAlg.Components.GateModel.Algorithm
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.ClassicalPool
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Size
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Space.Arithmetic
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Time
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Pool

/-! # Independent scalar observations of the actual borrowed-modulus program -/

namespace QuantumAlg.Factoring.RSA

noncomputable section

open Execution Measured.Runtime

variable {batchExtra : Nat} [configuration : Configuration batchExtra]

/-- The reusable measured bank owns this many two-level quantum systems. -/
public def qubitBoundAtCount (N count : Nat) : Nat :=
  (runtimeSpaceLimit N count) (.quantumSystems 2)

/-- Additional live data include both streams, the prepared operands and recovery. -/
public def classicalBitBoundAtCount (N count : Nat) : Nat :=
  (runtimeSpaceLimit N count) .classicalBits

/-- Each native gate count comes from its own independent physical ledger coordinate. -/
public def gateCountBoundAtCount (N count : Nat) (coordinate : AlgorithmGate.Coordinate) : Nat :=
  if count = 0 then 0 else
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model .empty)
      (.gate coordinate) (positiveQuantumBudget N count)

/-- This clock follows the actual measured chronology and is zero for the empty run. -/
public def quantumTimeBoundAtCount (N count : Nat) : Nat :=
  literalQuantumTime N Configuration.additionalMembers count

/-- The separate native classical ledger counts only actually charged classical operations. -/
public def classicalOperationBoundAtCount (N count : Nat) : Nat :=
  (runClassicalBudget N count).card

/-- Static size covers every stored subtree of the complete candidate at this count. -/
public def codeSizeBoundAtCount (N count : Nat) : Nat :=
  literalSyntaxBudget N Configuration.additionalMembers count

end

end QuantumAlg.Factoring.RSA
