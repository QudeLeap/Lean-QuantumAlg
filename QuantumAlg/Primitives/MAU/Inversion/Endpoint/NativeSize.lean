/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.MAU.Inversion.Endpoint.Execution
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Primitives.MAU.Inversion.Endpoint.Execution
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Accumulate.Program
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Accumulate.Runtime
import all QuantumAlg.Primitives.MAU.Multiplication.Accumulate.Gidney.Endpoint.Size
import all QuantumAlg.Primitives.MAU.Multiplication.Accumulate.Gidney.Program
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.CorrectedSchedule.Size
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Payload.Runtime.Size
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement
import all QuantumAlg.Components.Encoded.BitGates.CircuitLifting
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition

/-! # Stored size of the actual shared-EEA inversion execution -/

namespace QuantumAlg.MAU.Inversion

open QuantumAlg.MAU.Inversion.SharedEEA
open UnitaryCircuit

noncomputable section

private lemma middle_size_le (width : Nat) (modulus : Fin (2 ^ width + 1)) :
    (Accumulate.middleProgram width modulus).size ≤
      3 + width * (2 * Multiplication.Accumulate.Gidney.stageEventBound width + 2) := by
  have word : (Multiplication.Accumulate.Gidney.program width modulus 1).size ≤
      1 + width * (2 * Multiplication.Accumulate.Gidney.stageEventBound width + 2) := by
    rw [Multiplication.Accumulate.Gidney.program_size]
    have budget :=
      Multiplication.Accumulate.Gidney.gidneyAccumulate_event_count_bound width modulus 1
    have expand : width * (2 * Multiplication.Accumulate.Gidney.stageEventBound width + 2) =
        2 * (width * Multiplication.Accumulate.Gidney.stageEventBound width) + 2 * width := by
      ring
    rw [expand]
    omega
  have positioned : (Accumulate.middleProgram width modulus).size =
      1 + (Accumulate.middleBody width modulus).size := by
    unfold Accumulate.middleProgram EncodedBit.FullPlacement.place
    exact unitaryCircuit_placeAt_size _ _ _ _ _
  have embedded : (Accumulate.middleBody width modulus).size =
      1 + (Multiplication.Accumulate.Gidney.program width modulus 1).size :=
    unitaryCircuit_onBinaryPrefix_size (Accumulate.historyWidth width) _
  rw [positioned, embedded]
  omega

private lemma native_size_le (modulus : Nat) :
    (AccumulateRuntime.nativeProgram modulus).size ≤
      8 + 3 * CorrectedSchedule.codeSize modulus.size +
        modulus.size * (2 * Multiplication.Accumulate.Gidney.stageEventBound modulus.size + 2) := by
  by_cases nontrivial : 1 < modulus
  · let forward := Accumulate.forwardProgram modulus nontrivial
    have before := CorrectedSchedule.program_size_le modulus nontrivial
    have embeddedForward : forward.size =
        1 + (CorrectedSchedule.program modulus nontrivial).size := by
      exact unitaryCircuit_onBinaryPrefix_size modulus.size
        (CorrectedSchedule.program modulus nontrivial)
    have action := middle_size_le modulus.size (Accumulate.fittedModulus modulus)
    have joined := PayloadRuntime.computeUndo_size_le forward
      (Accumulate.middleProgram modulus.size (Accumulate.fittedModulus modulus))
    change (Accumulate.program modulus nontrivial).size ≤
      1 + 3 * forward.size +
        (Accumulate.middleProgram modulus.size (Accumulate.fittedModulus modulus)).size at joined
    let flagged := onBinaryPrefix 1 (Accumulate.program modulus nontrivial)
    have reassociated : (AccumulateRuntime.extendedProgram modulus nontrivial).size =
        flagged.size :=
      PayloadRuntime.canonicalCast_size (AccumulateRuntime.accumulatePayload_width modulus.size)
        flagged
    have flagSize : flagged.size = 1 + (Accumulate.program modulus nontrivial).size :=
      unitaryCircuit_onBinaryPrefix_size 1 (Accumulate.program modulus nontrivial)
    rw [AccumulateRuntime.nativeProgram, dite_eq_left nontrivial, reassociated, flagSize]
    omega
  · rw [AccumulateRuntime.nativeProgram, dite_eq_right nontrivial, unitaryCircuit_identity_size]
    omega

/-- Closed static allowance for preparation, placed data, compute and reverse compute. -/
public def codeSizeLimit (width : Nat) : Nat :=
  2 * InputPreparation.auxiliaryWidth width + 16 + 3 * CorrectedSchedule.codeSize width +
    width * (2 * Multiplication.Accumulate.Gidney.stageEventBound width + 2)

/-- The actual endpoint satisfies the same allowance at every admitted modulus. -/
public lemma algorithm_codeSize_le (modulus : Nat) :
    (algorithm modulus).run.code.size ≤ codeSizeLimit modulus.size := by
  have wrapper := PayloadRuntime.code_size_le modulus (modulus.size + 1)
    (AccumulateRuntime.nativeProgram modulus)
  have body := native_size_le modulus
  change (AccumulateRuntime.code modulus).size ≤ codeSizeLimit modulus.size
  change (AccumulateRuntime.code modulus).size ≤ _ at wrapper
  unfold codeSizeLimit
  omega

end

end QuantumAlg.MAU.Inversion
