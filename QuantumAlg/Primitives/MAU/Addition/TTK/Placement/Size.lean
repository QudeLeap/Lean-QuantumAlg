/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.Parallel.Size
import all QuantumAlg.Components.Encoded.BitGates.WirePlacement.Subsystem.Size
import all QuantumAlg.Components.GateModel.Algorithm.Adjoint.Resources.Empty
import all QuantumAlg.Components.GateModel.Algorithm.Adjoint.Size
import all QuantumAlg.Primitives.MAU.Addition.TTK.Placement.Resources

/-! # Count the actual parallel TTK adder and placed subtraction -/

namespace QuantumAlg.MAU.Addition.TTK

noncomputable section

open EncodedBit GateSpec UnitaryCircuit

/-- Both independent layers, the serial carry word and their sequence nodes are stored. -/
lemma parallelLowRipple_size (width : Nat) :
    (parallelLowRippleProgram width).size =
      2 * (parallelLowRippleProgram width).eventCost.card + 7 := by
  simp only [parallelLowRippleProgram, unitaryCircuit_seq_size, seq_eventCost,
    parallelProgramList_size_eventCard, gateSpec_programList_size_eventCard, Multiset.card_add]
  omega

namespace WordPlacement

variable {Data : Type} {frame : BinaryLabelEncoding Data} {width : Nat}
  (placement : WordPlacement frame width)

/-- The actual placed adder has two additional physical placement nodes. -/
lemma program_size :
    placement.program.size = 2 * placement.program.eventCost.card + 9 := by
  have shape : placement.program.size = 2 + (parallelLowRippleProgram width).size :=
    WireSubsystem.program_size placement.subsystem source_onto placement.onto
      (parallelLowRippleProgram width)
  rw [shape, parallelLowRipple_size, ttkParallelLowRipple_eventCost, program_eventCost]
  omega

/-- The actual subtraction counts its generated native adjoint with the same event ledger. -/
lemma subtractProgram_size_le :
    placement.subtractProgram.size ≤ 4 * placement.subtractProgram.eventCost.card + 17 := by
  have inverse := AlgorithmGate.oracleFreeAdjoints_size_le .empty placement.program
  have events : placement.subtractProgram.eventCost = placement.program.eventCost :=
    AlgorithmGate.algorithmGate_emptyAdjoints_eventCost placement.program
  change placement.subtractProgram.size + 1 ≤ 2 * placement.program.size at inverse
  rw [placement.program_size] at inverse
  rw [events]
  omega

end WordPlacement

end

end QuantumAlg.MAU.Addition.TTK
