/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.KeyGeneration.Specification
public import QuantumAlg.Algorithms.Factoring.RSA.Measured.Program.KeyAverage.Facts
public import QuantumAlg.Components.GateModel.Algorithm
public import QuantumAlg.Components.Classical.Model.BitWord
public import QuantumAlg.Core.Base.Model
public import QuantumAlg.Core.Execution.Input.Oracle
public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Instances.Native.RSA2048.Parameters
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.KeyAverage.Fixed

/-! # Original ordered-key averaging over the actual borrowed-input program -/

namespace QuantumAlg.Factoring.RSA2048

open EkeraHastadStyle.Canonical

noncomputable section

attribute [local instance] RSA.Configuration.rsa2048

variable {environment :
  (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model).Environment}
variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])

/-- Original ordered keys are followed by the actual new four-batch run at each public modulus. -/
public def keygenOutput {Reference : Register}
    (inputs : QuantumAlg.RSA.RSAKeyPairBits NativeRSA2048.primeBits →
      Execution.OracleInput ClassicalOracleModel.empty base Reference) :
    PMF (Nat × Nat × Option Nat) :=
  RSA.Measured.Runtime.FixedKey.keygenOutput base noQuantum environment
    inputs NativeRSA2048.keygenNonempty

/-- The actual original-key average reaches ninety-nine percent for every input/reference family. -/
public lemma success_ge_99 {Reference : Register}
    (inputs : QuantumAlg.RSA.RSAKeyPairBits NativeRSA2048.primeBits →
      Execution.OracleInput ClassicalOracleModel.empty base Reference) :
    ENNReal.ofReal ((99 : Real) / 100) ≤
      (keygenOutput (environment := environment) base noQuantum inputs).toOuterMeasure
        RSA.Measured.Program.KeyAverage.successEvent :=
  RSA.Measured.Runtime.FixedKey.success_ge_99 base noQuantum environment
    inputs NativeRSA2048.keygenNonempty

/-- Failure in the same original ordered-key average is strictly below one percent. -/
public lemma failure_lt_onePercent {Reference : Register}
    (inputs : QuantumAlg.RSA.RSAKeyPairBits NativeRSA2048.primeBits →
      Execution.OracleInput ClassicalOracleModel.empty base Reference) :
    1 - (keygenOutput (environment := environment) base noQuantum inputs).toOuterMeasure
        RSA.Measured.Program.KeyAverage.successEvent <
      ENNReal.ofReal ((1 : Real) / 100) :=
  RSA.Measured.Runtime.FixedKey.failure_lt_onePercent base noQuantum environment
    inputs NativeRSA2048.keygenNonempty

/-- The complete fixed-width key-average contract admits every normalized input/reference family. -/
@[expose] public def KeyGenerationSuccess : Prop :=
  ∀ (Reference : Register)
    (inputs : QuantumAlg.RSA.RSAKeyPairBits NativeRSA2048.primeBits →
      Execution.OracleInput ClassicalOracleModel.empty base Reference),
      ENNReal.ofReal ((99 : Real) / 100) ≤
        (keygenOutput (environment := environment) base noQuantum inputs).toOuterMeasure
          RSA.Measured.Program.KeyAverage.successEvent

/-- Fixed four-batch success belongs to the actual new run throughout the original key average. -/
public lemma keyGenerationSuccess : KeyGenerationSuccess (environment := environment)
  base noQuantum :=
  fun _ inputs => success_ge_99 (environment := environment) base noQuantum inputs

/-- Every supported populated output is one of its own generated primes,
including exceptional keys. -/
public lemma keygenOutput_some_sound {Reference : Register}
    (inputs : QuantumAlg.RSA.RSAKeyPairBits NativeRSA2048.primeBits →
      Execution.OracleInput ClassicalOracleModel.empty base Reference) {p q factor : Nat}
    (member : (p, q, some factor) ∈ (keygenOutput (environment := environment)
      base noQuantum inputs).support) :
    factor = p ∨ factor = q := by
  unfold keygenOutput RSA.Measured.Runtime.FixedKey.keygenOutput at member
  exact RSA.Measured.Runtime.GenericKey.keygenOutput_some_sound (batchExtra := 18)
    (width := 1024) (Reference := Reference) (p := p) (q := q) (factor := factor)
    base noQuantum environment inputs NativeRSA2048.keygenNonempty 4 member

end

end QuantumAlg.Factoring.RSA2048
