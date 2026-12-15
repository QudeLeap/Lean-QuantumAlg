/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.CorrectedSchedule
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.DecodedSchedule
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.InitializationResources
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.MicrostepResources
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.ForwardResources
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Native.Schedule
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Native.Microstep
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Initial.Frame
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Fold.Program.Gates
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Initial.Length.Write
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Output.Correction.Gates
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.ClockDecode
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.ClockDecode.Bit
import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition

/-! # Static syntax of the shared corrected EEA forward schedule -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.CorrectedSchedule

open EncodedBit.GateSpec UnitaryCircuit

noncomputable section

private lemma initial_size (modulus : Nat) :
    (InitialFrame.program modulus).size =
      2 * (InitialFrame.program modulus).eventCost.card + 3 := by
  have fold : (FoldProgram.nativeProgram modulus).size =
      2 * (FoldProgram.nativeProgram modulus).eventCost.card + 1 :=
    gateSpec_programList_size_eventCard _ .empty (FoldProgram.gates modulus)
  have write : (InitialLengthWrite.program modulus.size).size =
      2 * (InitialLengthWrite.program modulus.size).eventCost.card + 1 :=
    gateSpec_programList_size_eventCard _ .empty (InitialLengthWrite.gates modulus.size)
  rw [InitialFrame.program, unitaryCircuit_seq_size, seq_eventCost, Multiset.card_add]
  omega

private lemma decoderSequence_size (width : Nat) (indices : List (Fin (width.size + 2))) :
    (ClockDecode.sequence width indices).size =
      indices.length * (6 * (width + 2) + 3) + 1 := by
  induction indices with
  | nil =>
      simp only [ClockDecode.sequence, gateSpec_programList_size, List.length_nil,
        Nat.mul_zero, Nat.zero_mul, Nat.zero_add]
  | cons index rest ih =>
      have part : (ClockDecodeBit.program width index).size = 6 * (width + 2) + 1 := by
        rw [ClockDecodeBit.program, gateSpec_programList_size, ClockDecodeBit.gates_length]
        omega
      rw [ClockDecode.sequence, unitaryCircuit_seq_size, ClockDecode.bitProgram,
        unitaryCircuit_iterate_size, part, ih, List.length_cons]
      ring

/-- The numerical bound includes every stored fixed iteration body and correction. -/
def codeSize (width : Nat) : Nat :=
  2 * (InitializationResources.bound width + MicrostepResources.bound width +
    Addition.Gidney.biFlipEventBound (width + 3) + 2) +
      (width.size + 2) * (6 * (width + 2) + 3) + 10

/-- Use the same complete decoded and corrected schedule that the arithmetic endpoints execute. -/
lemma program_size_le (modulus : Nat) (nontrivial : 1 < modulus) :
    (program modulus nontrivial).size ≤ codeSize modulus.size := by
  let width := modulus.size
  let enough := PredicateLayout.modulus_length_width modulus nontrivial
  have firstCost := (InitializationResources.program_resources modulus).1
  change (InitialFrame.program modulus).eventCost.card ≤ InitializationResources.bound width
    at firstCost
  have first := initial_size modulus
  have stepCost := (MicrostepResources.program_resources width enough).1
  have step : (NativeMicrostep.program width enough).size =
      2 * (NativeMicrostep.program width enough).eventCost.card + 1 :=
    gateSpec_programList_size_eventCard _ .empty (NativeMicrostep.gates width enough)
  have decoder : (ClockDecode.program width).size =
      (width.size + 2) * (6 * (width + 2) + 3) + 1 := by
    unfold ClockDecode.program
    rw [decoderSequence_size, List.length_finRange]
  have corrected := ForwardResources.correction_count modulus
  rw [← OutputCorrection.outputCorrection_nativeProgram_eventCost] at corrected
  change (OutputCorrection.nativeProgram modulus).eventCost.card ≤
    Addition.Gidney.biFlipEventBound (width + 3) + 2 at corrected
  have correction : (OutputCorrection.nativeProgram modulus).size =
      2 * (OutputCorrection.nativeProgram modulus).eventCost.card + 1 :=
    gateSpec_programList_size_eventCard _ .empty (OutputCorrection.gates modulus)
  change 1 + (1 + (1 + (InitialFrame.program modulus).size +
      (1 + (NativeMicrostep.program width enough).size)) + (ClockDecode.program width).size) +
    (OutputCorrection.nativeProgram modulus).size ≤ codeSize width
  unfold codeSize
  omega

end

end QuantumAlg.MAU.Inversion.SharedEEA.CorrectedSchedule
