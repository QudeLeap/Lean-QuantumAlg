/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Simon.FixedSample.Solves
public import QuantumAlg.Algorithms.Simon.FixedSample.Native.Recovery.Size
public import QuantumAlg.Core.Base.UnitaryCircuit.Size
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Algorithms.Simon.FixedSample.Solves
import all QuantumAlg.Algorithms.Simon.FixedSample.Model
import all QuantumAlg.Algorithms.Simon.FixedSample.Native.Recovery.Size

/-! # Independent static allowance for the fixed-sample Simon entrypoint -/

namespace QuantumAlg.SimonsProblem

open FixedSample

noncomputable section

/-- The supplied sampling circuit has its own static allowance. The retained
sampler and paid recovery are charged from the original sample dimensions. -/
@[expose] public def codeSizeLimit (n : Nat) (κ : SecurityParameter) (samplingLimit : Nat) : Nat :=
  Native.recoverySizeLimit n (n + κ.value) samplingLimit

/-- The original algorithm uses the same paid sampling and retained recovery
whose complete syntax satisfies the independent allowance. -/
public lemma algorithm_run_size_le {n : Nat} (sampling : SamplingCircuit n)
    (κ : SecurityParameter) (samplingLimit : Nat)
    (bounded : sampling.circuit.size ≤ samplingLimit) :
    (algorithm sampling κ).run.code.size ≤ codeSizeLimit n κ samplingLimit := by
  have stored := Native.recoveryCode_size_le inputContext rfl n (sampleCount n κ)
    sampling samplingLimit bounded
  exact stored

end

end QuantumAlg.SimonsProblem
