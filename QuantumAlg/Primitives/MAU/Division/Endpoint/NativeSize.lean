/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.MAU.Division.Endpoint.Execution
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Primitives.MAU.Division.Endpoint.Execution
import all QuantumAlg.Primitives.MAU.Division.SharedEEA.Program
import all QuantumAlg.Primitives.MAU.Division.SharedEEA.Execution.Runtime
import all QuantumAlg.Primitives.MAU.Multiplication.VariableGidney.Endpoint.Size
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.CorrectedSchedule.Size
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Payload.Runtime.Size
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement
import all QuantumAlg.Components.Encoded.BitGates.CircuitLifting
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition

/-! # Stored size of the actual shared-EEA division execution -/

namespace QuantumAlg.MAU.Division

open QuantumAlg.MAU.Inversion.SharedEEA
open QuantumAlg.MAU.Division.SharedEEA.ExecutionLayout
open UnitaryCircuit

noncomputable section

private lemma middle_size_le (width : Nat) (modulus : Fin (2 ^ width + 1)) :
    (SharedEEA.middleProgram width modulus).size ≤
      3 + width * (2 * Multiplication.VariableGidney.stageEventBound width + 2) := by
  have word : (Multiplication.VariableGidney.program width modulus).size ≤
      1 + width * (2 * Multiplication.VariableGidney.stageEventBound width + 2) :=
    Multiplication.VariableGidney.prefix_size_le width modulus width (Nat.le_refl width)
  have positioned : (SharedEEA.middleProgram width modulus).size =
      1 + (SharedEEA.middleBody width modulus).size := by
    unfold SharedEEA.middleProgram EncodedBit.FullPlacement.place
    exact unitaryCircuit_placeAt_size _ _ _ _ _
  have embedded : (SharedEEA.middleBody width modulus).size =
      1 + (Multiplication.VariableGidney.program width modulus).size :=
    unitaryCircuit_onBinaryPrefix_size (SharedEEA.historyWidth width) _
  rw [positioned, embedded]
  omega

private lemma native_size_le (modulus : Nat) :
    (SharedEEA.ExecutionRuntime.nativeProgram modulus).size ≤
      8 + 3 * CorrectedSchedule.codeSize modulus.size +
        modulus.size * (2 * Multiplication.VariableGidney.stageEventBound modulus.size + 2) := by
  by_cases nontrivial : 1 < modulus
  · let forward := SharedEEA.forwardProgram modulus nontrivial
    have before := CorrectedSchedule.program_size_le modulus nontrivial
    have embeddedForward : forward.size =
        1 + (CorrectedSchedule.program modulus nontrivial).size := by
      exact unitaryCircuit_onBinaryPrefix_size (modulus.size + modulus.size)
        (CorrectedSchedule.program modulus nontrivial)
    have action := middle_size_le modulus.size (Accumulate.fittedModulus modulus)
    have joined := PayloadRuntime.computeUndo_size_le forward
      (SharedEEA.middleProgram modulus.size (Accumulate.fittedModulus modulus))
    change (SharedEEA.program modulus nontrivial).size ≤
      1 + 3 * forward.size +
        (SharedEEA.middleProgram modulus.size (Accumulate.fittedModulus modulus)).size at joined
    let flagged := SharedEEA.ExecutionRuntime.flagProgram modulus nontrivial
    have reassociated : (SharedEEA.ExecutionRuntime.nontrivialProgram modulus nontrivial).size =
        flagged.size :=
      PayloadRuntime.canonicalCast_size (divisionPayload_width modulus.size) flagged
    have flagSize : flagged.size = 1 + (SharedEEA.program modulus nontrivial).size :=
      unitaryCircuit_onBinaryPrefix_size 1 (SharedEEA.program modulus nontrivial)
    rw [SharedEEA.ExecutionRuntime.nativeProgram, dite_eq_left nontrivial, reassociated, flagSize]
    omega
  · rw [SharedEEA.ExecutionRuntime.nativeProgram, dite_eq_right nontrivial,
      unitaryCircuit_identity_size]
    omega

/-- Closed static allowance for preparation, placed data, compute and reverse compute. -/
public def codeSizeLimit (width : Nat) : Nat :=
  2 * InputPreparation.auxiliaryWidth width + 16 + 3 * CorrectedSchedule.codeSize width +
    width * (2 * Multiplication.VariableGidney.stageEventBound width + 2)

/-- The actual endpoint satisfies the same allowance at every admitted modulus. -/
public lemma algorithm_codeSize_le (modulus : Nat) :
    (algorithm modulus).run.code.size ≤ codeSizeLimit modulus.size := by
  have wrapper := PayloadRuntime.code_size_le modulus (payloadWidth modulus.size)
    (SharedEEA.ExecutionRuntime.nativeProgram modulus)
  have body := native_size_le modulus
  change (SharedEEA.ExecutionRuntime.code modulus).size ≤ codeSizeLimit modulus.size
  change (SharedEEA.ExecutionRuntime.code modulus).size ≤ _ at wrapper
  unfold codeSizeLimit
  omega

end

end QuantumAlg.MAU.Division
