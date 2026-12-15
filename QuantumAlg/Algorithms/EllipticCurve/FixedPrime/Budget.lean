/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Hybrid
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.NonGate.Hybrid
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Size
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Space
import all QuantumAlg.Components.GateModel.Algorithm.Resources.Hybrid
import all QuantumAlg.Core.Algorithm.Problem
import all QuantumAlg.Core.Execution.Circuit.Weighted

/-! # An independent resource budget for the generated fixed-prime algorithm -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime

open Execution EncodedBit

noncomputable section

variable (F : Field) (s rounds : Nat)

/-- A bound for every native label, including the small-order decision and final cleanup. -/
def events : ResourcePool model :=
  let charge := gates F s rounds
  AlgorithmGate.gateEnvelope BitWord.model .empty (charge .singleQubit) (charge .cnot)
      (charge .toffoli) + AlgorithmGate.nonGateEnvelope (NonGate.runBound F s rounds)

private def storage (bits systems : Nat) : SpacePool .quantum
  | .classicalBits => bits
  | .quantumSystems dimension => if (2 : ℕ+) = dimension then systems else 0

def budget : ResourceBudget model where
  events := events F s rounds
  resident := storage (residentBits F.w s rounds) (qubits F.w rounds)
  auxiliary := storage (auxiliaryBits F.w s rounds) (qubits F.w rounds)
  codeSize := staticSize F s rounds

attribute [local irreducible] Circuit.resourcePool Circuit.quantumTime Circuit.peakResidentSpace
  Circuit.peakAuxiliarySpace

variable (path : (run F s rounds).code.Path)

lemma all_events : (run F s rounds).code.resourcePool path ≤ events F s rounds := by
  let charge := gates F s rounds
  refine AlgorithmGate.complete_pool_le _ (NonGate.runBound F s rounds) (charge .singleQubit)
    (charge .cnot) (charge .toffoli) ?_
    (AlgorithmGate.NonGateBound.filter_le (NonGate.run_bound F s rounds) path)
  intro c
  have h := (native_bounds F s rounds).count c path
  cases c <;> exact h

lemma resident_le :
    (run F s rounds).code.peakResidentSpace path ≤ (budget F s rounds).resident := by
  intro axis
  cases axis with
  | classicalBits => exact (classical_peaks F s rounds path).1
  | quantumSystems d => exact (quantum_peaks F s rounds path d).1.le

lemma auxiliary_le :
    (run F s rounds).code.peakAuxiliarySpace path ≤ (budget F s rounds).auxiliary := by
  intro axis
  cases axis with
  | classicalBits => exact (classical_peaks F s rounds path).2
  | quantumSystems d => exact (quantum_peaks F s rounds path d).2

/-- The whole run, including classical events, for arbitrary nonnegative native durations. -/
lemma whole_depth (duration : Resource.Event model → Nat) :
    (run F s rounds).code.depth duration path ≤
      ResourcePool.weightedCount duration (events F s rounds) :=
  Circuit.depth_le_weightedCount_of_pool_le _ duration _ path (all_events F s rounds path)

end

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime
