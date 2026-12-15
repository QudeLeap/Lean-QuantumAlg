/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Base.Accounting.Space
import all QuantumAlg.Core.Base.Accounting.Space

/-! # Literal space counts for uniform physical layouts -/

namespace QuantumAlg.SpacePool

/-- A uniform physical layout has one literal native-axis multiplicity and no classical cells. -/
public lemma spacePool_ofQuantumLayout_uniform_eq_ofCounts
    (systemCount : Nat) (dimension : ℕ+) (identity : Fin systemCount → Nat)
    (distinct : Function.Injective identity) :
    ofQuantumLayout (QuantumLayout.uniform systemCount dimension identity distinct) =
      ofCounts [(.quantumSystems dimension, systemCount)] := by
  apply ext
  intro axis
  change count axis
      (ofQuantumLayout (QuantumLayout.uniform systemCount dimension identity distinct)) =
    count axis (ofCounts [(.quantumSystems dimension, systemCount)])
  cases axis with
  | classicalBits => simp only [count_classicalBits_ofQuantumLayout,
      spacePool_ofCounts_singleton, reduceCtorEq, ↓reduceIte]
  | quantumSystems query =>
      simp only [count_quantumSystems_ofQuantumLayout_uniform,
        spacePool_ofCounts_singleton, SpaceAxis.quantumSystems.injEq]

end QuantumAlg.SpacePool
