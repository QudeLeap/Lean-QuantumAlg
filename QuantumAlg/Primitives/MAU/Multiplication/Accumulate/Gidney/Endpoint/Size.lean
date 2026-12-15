/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.MAU.Multiplication.Accumulate.Gidney.Endpoint.Execution
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Primitives.MAU.Multiplication.Accumulate.Gidney.Endpoint.Execution
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Primitives.MAU.Multiplication.Accumulate.Gidney.Program
import all QuantumAlg.Primitives.MAU.Multiplication.Accumulate.Gidney.Stages
import all QuantumAlg.Primitives.MAU.Multiplication.Accumulate.Gidney.SmallStage
import all QuantumAlg.Primitives.MAU.Multiplication.Accumulate.Gidney.Stage
import all QuantumAlg.Util.Nat.FixedWidth.Modular.Word.Accumulate

/-! # Stored syntax of the original two-word modular multiply-accumulate -/

namespace QuantumAlg.MAU.Multiplication.Accumulate.Gidney

open UnitaryCircuit EncodedBit.GateSpec Nat.FixedWidth

private lemma stage_size : (width : Nat) → (index : Fin width) →
    (modulus : Fin (2 ^ width + 1)) → (constant : Fin (modulus.val + 1)) →
    (stageProgram width index modulus constant).size =
      2 * (stageProgram width index modulus constant).eventCost.card + 1
  | 0, index, _, _ => Fin.elim0 index
  | 1, _, _, _ => gateSpec_programList_size_eventCard _ _ _
  | 2, _, _, _ => gateSpec_programList_size_eventCard _ _ _
  | _ + 3, _, _, _ => gateSpec_programList_size_eventCard _ _ _

private lemma prefix_size (width : Nat) (modulus : Fin (2 ^ width + 1))
    (coefficient count : Nat) (within : count ≤ width) :
    (prefixProgram width modulus coefficient count within).size =
      2 * (prefixProgram width modulus coefficient count within).eventCost.card +
        2 * count + 1 := by
  induction count with
  | zero => rfl
  | succ index reached =>
    change ((prefixProgram width modulus coefficient index (by omega)).seq
      (stageProgram width ⟨index, by omega⟩ modulus
        (accumulateConstant modulus coefficient index))).size =
      2 * (((prefixProgram width modulus coefficient index (by omega)).seq
        (stageProgram width ⟨index, by omega⟩ modulus
          (accumulateConstant modulus coefficient index))).eventCost.card) +
        2 * (index + 1) + 1
    rw [unitaryCircuit_seq_size, seq_eventCost, Multiset.card_add, reached, stage_size]
    omega

/-- Each actual source-bit stage stores its complete controlled gate list. -/
lemma program_size (width : Nat) (modulus : Fin (2 ^ width + 1)) (coefficient : Nat) :
    (program width modulus coefficient).size =
      2 * (program width modulus coefficient).eventCost.card + 2 * width + 1 :=
  prefix_size width modulus coefficient width (Nat.le_refl width)

/-- The independent stage gate bound plus the literal list and placement nodes. -/
public def codeSizeLimit (width : Nat) : Nat := 3 + width * (2 * stageEventBound width + 2)

/-- Every real addressed stage and both wrapper nodes contribute to the complete output code. -/
public lemma algorithm_codeSize_le (width : Nat) (modulus : Fin (2 ^ width + 1))
    (coefficient : Nat) :
    (algorithm width modulus coefficient).run.code.size ≤ codeSizeLimit width := by
  change 1 + (nativeProgram width modulus coefficient).size ≤ codeSizeLimit width
  rw [nativeProgram, Execution.unitaryOfEqualWires_size, program_size]
  have counted := gidneyAccumulate_event_count_bound width modulus coefficient
  unfold codeSizeLimit
  rw [Nat.mul_add, Nat.mul_left_comm width 2, Nat.mul_comm width 2]
  omega

end QuantumAlg.MAU.Multiplication.Accumulate.Gidney
