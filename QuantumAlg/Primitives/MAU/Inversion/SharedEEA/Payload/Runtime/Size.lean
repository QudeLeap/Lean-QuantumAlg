/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Payload.Runtime
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Payload.Runtime.Frame
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Payload.Preparation
import all QuantumAlg.Components.Encoded.BitGates.Word.BasisLoad.Size
import all QuantumAlg.Components.GateModel.Algorithm.Adjoint.Size
import all QuantumAlg.Core.Execution.Preparation.Loaded
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Width
import all QuantumAlg.Core.Execution.Circuit.Size

/-! # Static size of the actual shared-EEA payload wrapper -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.PayloadRuntime

noncomputable section

lemma canonicalCast_size {source target : Nat} (same : source = target)
    (word : UnitaryCircuit AlgorithmGate.model .empty (QubitLayout.canonical source).toQuantum) :
    (word.castCanonicalQubitWidth same).size = word.size := by
  cases same
  rfl

lemma computeUndo_size_le {count : Nat} {layout : QuantumLayout count}
    (forward middle : UnitaryCircuit AlgorithmGate.model .empty layout) :
    (forward.seq (middle.seq (forward.dagger (AlgorithmGate.oracleFreeAdjoints .empty)))).size ≤
      1 + 3 * forward.size + middle.size := by
  have restored := AlgorithmGate.oracleFreeAdjoints_size_le .empty forward
  change 1 + forward.size + (1 + middle.size +
    (forward.dagger (AlgorithmGate.oracleFreeAdjoints .empty)).size) ≤ _
  omega

lemma code_size_le (modulus payloadWidth : Nat)
    (word : UnitaryCircuit AlgorithmGate.model .empty
      (PayloadRuntimeFrame.source modulus.size payloadWidth)) :
    (code modulus payloadWidth word).size ≤
      2 * InputPreparation.auxiliaryWidth modulus.size + 8 + word.size := by
  have loader := EncodedBit.Word.BasisLoad.program_size_le
    (InputPreparation.auxiliaryQubitLayout modulus.size) .empty
    (InputPreparation.loadConstant modulus)
  have load : (PayloadPreparation.loadProgram modulus payloadWidth).size ≤
      2 * InputPreparation.auxiliaryWidth modulus.size + 2 := by
    have placed : (PayloadPreparation.loadProgram modulus payloadWidth).size =
        1 + (EncodedBit.Word.BasisLoad.program
          (InputPreparation.auxiliaryQubitLayout modulus.size) .empty
          (InputPreparation.loadConstant modulus)).size := by
      unfold PayloadPreparation.loadProgram Execution.PreparationLoaded.program
      exact UnitaryCircuit.unitaryCircuit_placeAt_size _ _ _ _ _
    omega
  have placed : (program modulus.size payloadWidth word).size = 1 + word.size := by
    unfold program PayloadRuntimeFrame.program
    exact UnitaryCircuit.unitaryCircuit_placeAt_size _ _ _ _ _
  change 1 + (1 + 1 + (1 + (PayloadPreparation.loadProgram modulus payloadWidth).size)) +
    (1 + (program modulus.size payloadWidth word).size) ≤ _
  omega

end

end QuantumAlg.MAU.Inversion.SharedEEA.PayloadRuntime
