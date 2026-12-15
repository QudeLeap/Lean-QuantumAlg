/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Factoring.RSA.Configuration
public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.KeyGeneration.Specification
public import QuantumAlg.Algorithms.Factoring.RSA.Measured.Program.KeyAverage.Facts
public import QuantumAlg.Components.GateModel.Algorithm
public import QuantumAlg.Components.Classical.Model.BitWord
public import QuantumAlg.Core.Base.Model
public import QuantumAlg.Core.Execution.Input.Oracle
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.KeyAverage.Generic
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Finite.Calibration

/-! # Original ordered-key averaging over the actual borrowed-input program -/

namespace QuantumAlg.Factoring.RSA

open EkeraHastadStyle.Canonical

noncomputable section

variable [Configuration]

variable {environment :
  (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model).Environment}
variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])

/-- Original ordered-key averaging observes the same actual single-control algorithm.
The input family admits arbitrary correlations between the key and the initial reference. -/
public def keygenOutput (bitWidth : Nat)
    (nonempty : Nonempty (QuantumAlg.RSA.RSAKeyPairBits bitWidth))
    (η : Real) {Reference : Register}
    (inputs : QuantumAlg.RSA.RSAKeyPairBits bitWidth →
      Execution.OracleInput ClassicalOracleModel.empty base Reference) :
    PMF (Nat × Nat × Option Nat) :=
  Measured.Runtime.GenericKey.keygenOutputDistribution base noQuantum environment inputs
    nonempty (NativeFiniteRetry.Calibration.retryCount η)

/-- The full target retains original ordered keys and the actual new public algorithm. -/
@[expose] public def AsymptoticKeygenSuccess (η : Real) : Prop :=
  ∀ᶠ bitWidth in Filter.atTop,
    ∀ nonempty : Nonempty (QuantumAlg.RSA.RSAKeyPairBits bitWidth),
      QuantumAlg.RSA.GeneratorOrder.effectiveCutoffBits ≤ bitWidth →
      ∀ (Reference : Register)
        (inputs : QuantumAlg.RSA.RSAKeyPairBits bitWidth →
          Execution.OracleInput ClassicalOracleModel.empty base Reference),
        ENNReal.ofReal (1 - η) ≤
          (keygenOutput (environment := environment)
            base noQuantum bitWidth nonempty η inputs).toOuterMeasure
            Measured.Program.KeyAverage.successEvent

/-- The original eventual full target holds for the actual single-control key average. -/
public lemma asymptoticKeygenSuccess (η : Real)
    (etaPositive : 0 < η) (_etaLessOne : η < 1) :
    AsymptoticKeygenSuccess (environment := environment) base noQuantum η :=
  Measured.Runtime.GenericKey.keygen_eventually_ge_target base noQuantum environment η etaPositive

end

end QuantumAlg.Factoring.RSA
