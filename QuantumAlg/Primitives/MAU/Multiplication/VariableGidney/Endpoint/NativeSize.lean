/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Primitives.MAU.Multiplication.VariableGidney.Program
import all QuantumAlg.Primitives.MAU.Multiplication.VariableGidney.Stage

/-! # Stored syntax of the actual three-word variable multiplier -/

namespace QuantumAlg.MAU.Multiplication.VariableGidney

open UnitaryCircuit EncodedBit.GateSpec

private lemma stage_size (width : Nat) (modulus : Fin (2 ^ width + 1)) (index : Fin width) :
    (stageProgram width modulus index).size =
      2 * (stageProgram width modulus index).eventCost.card + 1 :=
  gateSpec_programList_size_eventCard _ _ _

private lemma prefix_size (width : Nat) (modulus : Fin (2 ^ width + 1))
    (count : Nat) (within : count ≤ width) :
    (prefixProgram width modulus count within).size =
      2 * (prefixProgram width modulus count within).eventCost.card + 2 * count + 1 := by
  induction count with
  | zero => rfl
  | succ index reached =>
    change ((prefixProgram width modulus index (by omega)).seq
      (stageProgram width modulus ⟨index, by omega⟩)).size =
      2 * (((prefixProgram width modulus index (by omega)).seq
        (stageProgram width modulus ⟨index, by omega⟩)).eventCost.card) + 2 * (index + 1) + 1
    rw [unitaryCircuit_seq_size, seq_eventCost, Multiset.card_add, reached, stage_size]
    omega

/-- Each coherent stage retains its whole gate list, identity and sequence node. -/
lemma program_size (width : Nat) (modulus : Fin (2 ^ width + 1)) :
    (program width modulus).size = 2 * (program width modulus).eventCost.card + 2 * width + 1 :=
  prefix_size width modulus width (Nat.le_refl width)

end QuantumAlg.MAU.Multiplication.VariableGidney
