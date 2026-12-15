/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.QFT.Native.Inverse
import all QuantumAlg.Primitives.QFT.Native.Inverse
import all QuantumAlg.Primitives.QFT.Native.Depth
import all QuantumAlg.Primitives.QFT.Native
import all QuantumAlg.Primitives.QFT.Lowering.Depth
import all QuantumAlg.Primitives.QFT.Source.Depth
import all QuantumAlg.Core.Base.UnitaryCircuit.Adjoint.Depth
import all QuantumAlg.Components.GateModel.Algorithm.Adjoint.Resources

/-!
# Dependency depth of the generated inverse QFT

Default-model native adjoints each take one native instruction. The generic
preservation theorem therefore transfers the forward word's complete depth.
-/

namespace QuantumAlg.QuantumFourierTransform.Native

noncomputable section

/-- The serial phase expansion and parallel final reversal determine the inverse depth. -/
public def inverseDuration (width singleQubit cnot : Nat) : Nat :=
  width * singleQubit +
    width.choose 2 * (singleQubit + singleQubit + cnot + singleQubit + cnot) +
      (if width / 2 = 0 then 0 else cnot + cnot + cnot)

private lemma inverse_weighted_eq_forward (oracles : OracleModel) (width : Nat)
    (duration : Resource.Event (.quantum AlgorithmGate.model oracles) → Nat) :
    (inverseCircuit oracles width).evaluatedEventDepth duration =
      (circuit .empty width).evaluatedEventDepth
        (fun event => duration (AlgorithmGate.oracleFreeEvent oracles event)) := by
  apply UnitaryCircuit.dagger_evaluatedEventDepth (circuit .empty width)
    (AlgorithmGate.oracleFreeAdjoints oracles)
    (fun event => duration (AlgorithmGate.oracleFreeEvent oracles event)) duration
  · intro count layout application
    change duration (.gate (AlgorithmGate.adjointApplication application).coordinate) =
      duration (AlgorithmGate.oracleFreeEvent oracles (.gate application.coordinate))
    simp only [AlgorithmGate.algorithmGate_adjointApplication_coordinate,
      AlgorithmGate.oracleFreeEvent]
  · intro count layout application
    exact False.elim (OracleModel.Occurrence.no_empty_oracle_occurrence application.occurrence)

/-- The actual inverse word has the exact duration of its retained native dependencies. -/
public lemma inverseCircuit_duration (oracles : OracleModel) (width : Nat)
    (duration : Resource.Event (.quantum AlgorithmGate.model oracles) → Nat) :
    (inverseCircuit oracles width).evaluatedEventDepth duration =
      inverseDuration width (duration (.gate .singleQubit)) (duration (.gate .cnot)) := by
  simp only [inverse_weighted_eq_forward, circuit, Lowering.lower_weighted_depth,
    Source.qftSource_circuit_depth, Lowering.weightedSourceDuration,
    AlgorithmGate.oracleFreeEvent, inverseDuration]

/-- Inversion retains all layers of the actual phase and SWAP expansions. -/
public lemma qftNative_inverseCircuit_unit_depth (oracles : OracleModel) (n : Nat) :
    (inverseCircuit oracles n).evaluatedEventDepth (fun _ => 1) =
      n + 5 * n.choose 2 + (if n / 2 = 0 then 0 else 3) := by
  exact (AlgorithmGate.algorithmGate_oracleFreeAdjoints_unit_depth oracles
    (circuit .empty n)).trans (qftNative_circuit_unit_depth .empty n)

end

end QuantumAlg.QuantumFourierTransform.Native
