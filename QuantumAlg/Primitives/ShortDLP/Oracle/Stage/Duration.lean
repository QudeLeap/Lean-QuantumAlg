/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.Oracle.Stage
import all QuantumAlg.Components.Gates.Hadamard.Layer
import all QuantumAlg.Primitives.QFT.Native.Inverse.Depth
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Prefix
import all QuantumAlg.Core.Base.UnitaryCircuit

/-! # Literal durations for the original parallel preparation and readout -/

namespace QuantumAlg.ShortDLP.DeclaredStage

noncomputable section

/-- The empty exponent bank has no preparation dependency. -/
def preparationDuration (params : RegisterParameters) (singleQubit : Nat) : Nat :=
  if firstBits params + params.ell = 0 then 0 else singleQubit

/-- Both original inverse Fourier words are included in the parallel maximum. -/
def readoutDuration (params : RegisterParameters) (singleQubit cnot : Nat) : Nat :=
  max (QuantumFourierTransform.Native.inverseDuration (firstBits params) singleQubit cnot)
    (QuantumFourierTransform.Native.inverseDuration params.ell singleQubit cnot)

/-- The actual placed Hadamards realize the independent preparation duration. -/
lemma prepare_duration (N : Nat) (params : RegisterParameters)
    (operations : ClassicalOpModel) (services : ClassicalOracleModel)
    (duration : Resource.Event (.quantum AlgorithmGate.model (oracle N params)
      operations services) → Nat) :
    DepthExpr.depthEval duration ((prepare N params).eventDepth operations services) =
      preparationDuration params (duration (.gate .singleQubit)) := by
  rw [UnitaryCircuit.unitaryCircuit_duration_classical_context, prepare,
    UnitaryCircuit.unitaryCircuit_onBinaryPrefix_evaluatedEventDepth]
  exact Gate.HadamardLayer.hadamardLayer_circuit_duration (oracle N params)
    (firstBits params + params.ell) (UnitaryCircuit.classicalContextDuration duration)

/-- Independent widths and durations reproduce the actual parallel inverse depth. -/
lemma readout_duration (N : Nat) (params : RegisterParameters)
    (operations : ClassicalOpModel) (services : ClassicalOracleModel)
    (duration : Resource.Event (.quantum AlgorithmGate.model (oracle N params)
      operations services) → Nat) :
    DepthExpr.depthEval duration ((readout N params).eventDepth operations services) =
      readoutDuration params (duration (.gate .singleQubit)) (duration (.gate .cnot)) := by
  rw [UnitaryCircuit.unitaryCircuit_duration_classical_context]
  simp only [readout, UnitaryCircuit.unitaryCircuit_onBinaryPrefix_evaluatedEventDepth,
    readoutPair, UnitaryCircuit.evaluatedEventDepth_parallel,
    UnitaryCircuit.relabel_evaluatedEventDepth,
    QuantumFourierTransform.Native.inverseCircuit_duration,
    UnitaryCircuit.classicalContextDuration, readoutDuration]

end

end QuantumAlg.ShortDLP.DeclaredStage
