/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Endpoint.Execution
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Endpoint.Execution
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Inverse.Runtime
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Inverse.Runtime.Frame
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Inverse.Resources
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Inverse.Preparation
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Native.Inverse.Gates
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.ForwardResources
import all QuantumAlg.Components.Encoded.BitGates.Word.BasisLoad.Size
import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size
import all QuantumAlg.Core.Execution.Preparation.Loaded
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-! # Static size of the actual shared-EEA standalone inverse -/

namespace QuantumAlg.MAU.Inversion.SharedEEA

noncomputable section

private lemma load_size_le (modulus : Nat) :
    (InversePreparation.loadProgram modulus).size ≤
      2 * InputPreparation.auxiliaryWidth modulus.size + 2 := by
  have loader := EncodedBit.Word.BasisLoad.program_size_le
    (InputPreparation.auxiliaryQubitLayout modulus.size) .empty
    (InputPreparation.loadConstant modulus)
  have placed : (InversePreparation.loadProgram modulus).size =
      1 + (EncodedBit.Word.BasisLoad.program (InputPreparation.auxiliaryQubitLayout modulus.size)
        .empty (InputPreparation.loadConstant modulus)).size := by
    unfold InversePreparation.loadProgram Execution.PreparationLoaded.program
    exact UnitaryCircuit.unitaryCircuit_placeAt_size _ _ _ _ _
  omega

private lemma native_size_le (modulus : Nat) :
    (InverseRuntime.nativeProgram modulus).size ≤
      2 * ForwardResources.xorBound modulus.size + 1 := by
  have events := InverseResources.native_count modulus
  by_cases nontrivial : 1 < modulus
  · have selected : (InverseRuntime.nativeProgram modulus).size =
        2 * (InverseRuntime.nativeProgram modulus).eventCost.card + 1 := by
      rw [InverseRuntime.nativeProgram, dite_eq_left nontrivial]
      exact EncodedBit.GateSpec.gateSpec_programList_size_eventCard _ .empty _
    omega
  · rw [InverseRuntime.nativeProgram, dite_eq_right nontrivial,
      UnitaryCircuit.unitaryCircuit_identity_size]
    omega

/-- The independent width bound counts the literal inverse, seed load and all placements. -/
public def codeSizeLimit (width : Nat) : Nat :=
  2 * InputPreparation.auxiliaryWidth width + 2 * ForwardResources.xorBound width + 9

/-- The actual complete algorithm also satisfies the bound at the modulus-one fallback. -/
public lemma algorithm_codeSize_le (modulus : Nat) :
    (algorithm modulus).run.code.size ≤ codeSizeLimit modulus.size := by
  have load := load_size_le modulus
  have arithmetic := native_size_le modulus
  have placed : (InverseRuntime.program modulus).size =
      1 + (InverseRuntime.nativeProgram modulus).size := by
    unfold InverseRuntime.program InverseRuntimeFrame.program
    exact UnitaryCircuit.unitaryCircuit_placeAt_size _ _ _ _ _
  change 1 + (1 + 1 + (1 + (InversePreparation.loadProgram modulus).size)) +
    (1 + (InverseRuntime.program modulus).size) ≤
      2 * InputPreparation.auxiliaryWidth modulus.size +
        2 * ForwardResources.xorBound modulus.size + 9
  omega

end

end QuantumAlg.MAU.Inversion.SharedEEA
