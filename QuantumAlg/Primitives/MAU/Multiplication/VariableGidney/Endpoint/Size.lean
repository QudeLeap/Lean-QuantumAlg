/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.MAU.Multiplication.VariableGidney.Endpoint
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Primitives.MAU.Multiplication.VariableGidney.Endpoint
import all QuantumAlg.Primitives.MAU.Multiplication.VariableGidney.Endpoint.Execution
import all QuantumAlg.Primitives.MAU.Multiplication.VariableGidney.Program
import all QuantumAlg.Primitives.MAU.Multiplication.VariableGidney.Stage
import all QuantumAlg.Primitives.MAU.Multiplication.VariableGidney.Resources
import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size

/-! # Static allowance of the actual variable modular multiplier -/

namespace QuantumAlg.MAU.Multiplication.VariableGidney

open EncodedBit.GateSpec

noncomputable section

private lemma prefix_size_le (width : Nat) (modulus : Fin (2 ^ width + 1)) (count : Nat)
    (within : count ≤ width) :
    (prefixProgram width modulus count within).size ≤
      1 + count * (2 * stageEventBound width + 2) := by
  induction count with
  | zero =>
      change 1 ≤ 1 + 0 * (2 * stageEventBound width + 2)
      omega
  | succ index ih =>
      let selected : Fin width := ⟨index, by omega⟩
      have stage := gateSpec_programList_size_le (QubitLayout.canonical (encoding width).width)
        .empty (stageGates width modulus selected) (stageEventBound width)
        (variableGidney_stageGates_length_bound width modulus selected)
      change (stageProgram width modulus selected).size ≤ 2 * stageEventBound width + 1 at stage
      change 1 + (prefixProgram width modulus index (by omega)).size +
        (stageProgram width modulus selected).size ≤ _
      rw [Nat.succ_mul]
      have first := ih (by omega)
      omega

/-- Every stored controlled list and the two actual wrapper nodes are included. -/
public def codeSizeLimit (width : Nat) : Nat := 3 + width * (2 * stageEventBound width + 2)

/-- The actual variable multiplier fits the independent width-only allowance. -/
public lemma algorithm_codeSize_le (width : Nat) (modulus : Fin (2 ^ width + 1)) :
    (algorithm width modulus).run.code.size ≤ codeSizeLimit width := by
  have body : (program width modulus).size ≤ 1 + width * (2 * stageEventBound width + 2) :=
    prefix_size_le width modulus width (Nat.le_refl width)
  have word : (nativeProgram width modulus).size = 1 + (program width modulus).size := by
    unfold nativeProgram
    exact Execution.unitaryOfEqualWires_size _ _ _ _
  change 1 + (nativeProgram width modulus).size ≤ 3 + width * (2 * stageEventBound width + 2)
  omega

end

end QuantumAlg.MAU.Multiplication.VariableGidney
