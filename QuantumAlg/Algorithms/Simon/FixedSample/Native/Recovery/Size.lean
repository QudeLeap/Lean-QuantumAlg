/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Simon.FixedSample.Native.Recovery
import all QuantumAlg.Algorithms.Simon.FixedSample.Native.Size
import all QuantumAlg.Components.Classical.GF2.Native.Retained.Size

/-!
# Independent static size of sampling followed by recovery

The external sample word has a separate allowance. Every internal sampling
and recovery constructor is charged by dimensions and repetition counts,
including the sequence joining the two actual programs.
-/

namespace QuantumAlg.SimonsProblem.FixedSample.Native

open Execution

noncomputable section

/-- Independent static budget for the complete sampler and retained GF(2) recovery. -/
public def recoverySizeLimit (n count samplerSize : Nat) : Nat :=
  samplingCodeSize n count samplerSize +
    ClassicalRoutines.GF2.Native.recoveryCodeSize count n + 1

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (n count : Nat)

/-- Both real programs meet the dimension-only bound and independent supplied-word allowance. -/
lemma recoveryCode_size_le (sampling : SamplingCircuit n) (samplerSize : Nat)
    (bounded : sampling.circuit.size ≤ samplerSize) :
    (recoveryCode base noQuantum n count sampling).size ≤ recoverySizeLimit n count samplerSize :=
  by
  have sampled := code_size_le base noQuantum n sampling samplerSize bounded count
  have recovered := ClassicalRoutines.GF2.Native.retainedCircuit_size_le
    (model := executionModel n) (samplesInput base noQuantum n count)
    (context base noQuantum n count).canonicalFreshKey
    (context base noQuantum n count).canonicalFreshKey_fresh
  change 1 + (code base noQuantum n count sampling).size + _ ≤ _
  calc
    _ ≤ 1 + samplingCodeSize n count samplerSize +
        ClassicalRoutines.GF2.Native.recoveryCodeSize count n :=
      Nat.add_le_add (Nat.add_le_add_left sampled 1) recovered
    _ = recoverySizeLimit n count samplerSize := by
      unfold recoverySizeLimit
      omega

/-- The bound applies to the code of the actual run with retained recovery. -/
lemma recoveryRun_size_le (sampling : SamplingCircuit n) (samplerSize : Nat)
    (bounded : sampling.circuit.size ≤ samplerSize) :
    (recoveryRun base noQuantum n count sampling).code.size ≤
      recoverySizeLimit n count samplerSize :=
  recoveryCode_size_le base noQuantum n count sampling samplerSize bounded

end

end QuantumAlg.SimonsProblem.FixedSample.Native
