/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Construction
import all QuantumAlg.Algorithms.OrderFinding.Sampling.Native.Framed.Size
import all QuantumAlg.Algorithms.OrderFinding.Native.Size
import all QuantumAlg.Primitives.QFT.Native.Size
import all QuantumAlg.Primitives.QFT.Source.Size
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-!
# Independent complete syntax bound for actual runtime order finding

The fixed sampler retains the whole native/QFT tree and its physical
embeddings, every actual measured cell and the real packing instruction.
Actual runtime recovery counts both stored Boolean arms and every lexical
scope. The final result retain and both outer sequence nodes also contribute.
-/

namespace QuantumAlg.OrderFinding.ShorSourceJoint.SourceRuntimeEndpoint

noncomputable section

/-- A closed dimension-only quadratic bound for the entire fixed execution syntax. -/
public def codeSize (t : Nat) : Nat := 22 * t * t + 122 * t + 44 * (t / 2) + 207

/-- Every stored constructor of the same actual program fits the independent polynomial. -/
lemma code_size_le (t width : Nat) : (code t width).size ≤ codeSize t := by
  have recovered := ClassicalRoutines.OrderRecovery.Native.Runtime.into_size
    (model := Sampling.Native.Framed.model t width)
    (modulusInput t width) (baseInput t width) (sampleInput t width) (resultRef t width)
  change (recoveryCode t width).size ≤
    ClassicalRoutines.OrderRecovery.Native.Runtime.codeSize t at recovered
  rw [code, Circuit.circuit_seq_size, recoveryStage, Circuit.circuit_seq_size,
    Circuit.circuit_retain_size]
  have sampled := Sampling.Native.Framed.code_size_le
    (pre width) (pre_quantumWires width) t width
  change (samplingCode t width).size ≤ Sampling.Native.Framed.codeSize t at sampled
  calc
    _ ≤ 1 + Sampling.Native.Framed.codeSize t +
        (1 + 1 + ClassicalRoutines.OrderRecovery.Native.Runtime.codeSize t) :=
      Nat.add_le_add (Nat.add_le_add_left sampled 1) (Nat.add_le_add_left recovered (1 + 1))
    _ = codeSize t := by
      unfold codeSize Sampling.Native.Framed.codeSize OrderFinding.Native.codeSize
        QuantumFourierTransform.Native.inverseCodeSize QuantumFourierTransform.Source.codeSize
        ClassicalRoutines.OrderRecovery.Native.Runtime.codeSize
      ring

end

end QuantumAlg.OrderFinding.ShorSourceJoint.SourceRuntimeEndpoint
