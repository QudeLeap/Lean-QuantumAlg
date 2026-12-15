/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.AmplitudeAmplification.Endpoint.Execution
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Primitives.AmplitudeAmplification.Endpoint.Execution
import all QuantumAlg.Primitives.AmplitudeAmplification.Execution
import all QuantumAlg.Primitives.AmplitudeAmplification.Program
import all QuantumAlg.Components.Oracle.ZeroReflection.Workspace
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size

/-! # Stored syntax of the actual amplitude amplification program -/

namespace QuantumAlg.AmplitudeAmplification

open Execution UnitaryCircuit ZeroReflection.Workspace

noncomputable section

private lemma preparation_size (n k : Nat) : (Native.preparation n k).size = 2 := rfl

private lemma step_size_le (n k : Nat) (nonzero : k ≠ 0) :
    (Native.step n k nonzero).size ≤ 20 * n + 19 := by
  have invert : (Native.inversePreparation n k).size = 2 := rfl
  have good : (Native.goodReflection n k).size = 2 := rfl
  have reflected := reflection_size_le (Native.oracles n) n k nonzero
  simp only [Native.step, unitaryCircuit_seq_size, preparation_size, invert, good]
  omega

private lemma program_size_le (n k : Nat) : (Native.program n k).size ≤ 20 * n + 23 := by
  by_cases zero : k = 0
  · rw [Native.program, dite_eq_left zero, preparation_size]
    omega
  · have step := step_size_le n k zero
    rw [Native.program, dite_eq_right zero, unitaryCircuit_seq_size,
      unitaryCircuit_iterate_size, preparation_size]
    omega

/-- Static cost includes the stored body of every actual nonempty amplification loop. -/
lemma code_size_le (n k : Nat) : (code n k).size ≤ 20 * n + 27 := by
  have placed : (nativeProgram n k).size = 1 + (Native.program n k).size :=
    unitaryOfEqualWires_size (QuantumSignature.qubits (totalQubits n k)).canonicalPlacement.layout
      (post n k).quantumLayout (post_canonical_wires n k) (Native.program n k)
  have bounded := program_size_le n k
  simp only [code, preparationCode, Circuit.circuit_seq_size, Circuit.circuit_unitary_size,
    Circuit.circuit_prepareZero_size, placed]
  omega

/-- Independent public-width allowance for its stored iteration and restoration nodes. -/
public def codeSizeLimit (n : Nat) : Nat := 20 * n + 38

/-- Both the zero-count and positive-count complete runs satisfy the allowance. -/
public lemma algorithm_codeSize_le (n k : Nat) :
    (algorithm n k).run.code.size ≤ codeSizeLimit n := by
  change (code n k).size ≤ codeSizeLimit n
  have bound := code_size_le n k
  unfold codeSizeLimit
  omega

end

end QuantumAlg.AmplitudeAmplification
