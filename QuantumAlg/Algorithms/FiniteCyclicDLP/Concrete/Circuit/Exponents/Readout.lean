/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Preparation
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Concrete.Circuit.Exponents.Pair
import all QuantumAlg.Primitives.QFT.Native.Inverse.FourierMatrix
import all QuantumAlg.Core.Base.Tensor.Certified
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary

/-! # The original paired exponent readout circuit and its full matrix -/

namespace QuantumAlg.FiniteCyclicDLP.ConcreteCircuitAccess.Readout

noncomputable section

universe u

variable {G : Type u} [Group G]

/-- Two actual inverse QFT words on the exponent registers. -/
def exponentReadoutCircuit (P : KnownOrderProblem G) (oracles : OracleModel := .empty) :
    UnitaryCircuit AlgorithmGate.model oracles
      (QuantumSignature.qubits (orderWidth P + orderWidth P)).canonicalPlacement.layout :=
  pairConsecutiveCircuit (QuantumFourierTransform.Native.inverseCircuit oracles (orderWidth P))

/-- The readout implements exactly the tensor of the two negative-phase Fourier transforms. -/
lemma exponentReadoutCircuit_binaryMatrix
    (P : KnownOrderProblem G) (oracles : OracleModel := .empty)
    {environment : oracles.Interpretation} :
    ((exponentReadoutCircuit P oracles).binaryMatrix environment) =
      (star (QFTOperator (orderWidth P))).tensor
        (star (QFTOperator (orderWidth P))) := by
  rw [exponentReadoutCircuit, pairConsecutiveCircuit_binaryMatrix]
  have fourier := QuantumFourierTransform.Native.qftNative_inverseCircuit_binaryMatrix
    oracles (orderWidth P) environment
  change (QuantumFourierTransform.Native.onBinaryLabels
      (QuantumFourierTransform.Native.inverseCircuit oracles (orderWidth P)) environment).tensor
      (QuantumFourierTransform.Native.onBinaryLabels
        (QuantumFourierTransform.Native.inverseCircuit oracles (orderWidth P)) environment) = _
  rw [fourier]

end

end QuantumAlg.FiniteCyclicDLP.ConcreteCircuitAccess.Readout
