/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.Toffoli.Refinement
public import QuantumAlg.Core.Base.UnitaryCircuit.Size.Refinement
import all QuantumAlg.Components.Gates.Toffoli.Refinement
import all QuantumAlg.Components.Gates.Toffoli.Construction
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Refinement
import all QuantumAlg.Core.Base.UnitaryCircuit.Realization.Native

/-!
# Complete stored syntax of the actual Toffoli substitution

The unchanged local word has fifteen native leaves and fourteen sequence nodes.
Its original-application placement adds one embedding node. Substitution retains
all surrounding constructors and every other native or granted-query leaf.
-/

namespace QuantumAlg.Gate.Toffoli
noncomputable section

/-- The actual fifteen-instruction local tree contains twenty-nine stored nodes. -/
lemma toffoliExpansion_circuit_size (oracles : OracleModel) :
    (circuit oracles).size = 29 := rfl

private lemma nativeExpansion_size_le (oracles : OracleModel) {count : Nat}
    {ambient : QuantumLayout count}
    (application : GateModel.Application AlgorithmGate.model ambient) :
    (nativeExpansion oracles application).circuit.size ≤ 30 := by
  rcases application with ⟨⟨token, placement⟩, embedding⟩
  cases token with
  | toffoli =>
      change (UnitaryCircuit.placeAt _ _ _ _ (circuit oracles)).size ≤ 30
      simpa only [UnitaryCircuit.unitaryCircuit_placeAt_size,
        toffoliExpansion_circuit_size] using (show 30 ≤ 30 from le_rfl)
  | cnot => change 1 ≤ 30; decide
  | singleQubit operator => change 1 ≤ 30; decide

/-- The actual expanded tree has at most thirty times the original stored nodes. -/
lemma toffoliExpansion_size_le {oracles : OracleModel} {count : Nat}
    {ambient : QuantumLayout count} (source : UnitaryCircuit AlgorithmGate.model oracles ambient) :
    (expand source).size ≤ 30 * source.size := by
  apply UnitaryCircuit.refine_size_le source (expansionInstructions oracles) 30 (by decide)
  · intro width layout application
    exact nativeExpansion_size_le oracles application
  · intro width layout application
    change 1 ≤ 30
    decide

end
end QuantumAlg.Gate.Toffoli
