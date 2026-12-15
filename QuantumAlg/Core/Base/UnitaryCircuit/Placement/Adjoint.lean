/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.UnitaryCircuit.Placement
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Prefix
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Suffix
import all QuantumAlg.Core.Base.Layout.Quantum.Embedding.Adjoint

/-!
# Exact adjoint matrices under actual native placement

These equalities compare already constructed words. They preserve every
complementary system and do not assert equality of instruction lists.
-/

namespace QuantumAlg.UnitaryCircuit

noncomputable section

/-- Physical operator placement commutes with the adjoint on the original subsystem. -/
lemma operatorAt_star {small large : Nat} (source : QuantumLayout small)
    (target : QuantumLayout large) (position : Fin small ↪ Fin large)
    (dimensions : ∀ index,
      (source.wire index).dimension = (target.wire (position index)).dimension)
    (operator : UnitaryOperator source.register) :
    operatorAt source target position dimensions (star operator) =
      star (operatorAt source target position dimensions operator) := by
  unfold operatorAt
  rw [UnitaryOperator.unitaryOperator_reindex_star,
    QuantumLayout.Embedding.embedding_liftOperator_star]

/-- Two actual words with adjoint matrices retain that relation at the same physical positions. -/
lemma placeAt_matrix_star {small large : Nat} (source : QuantumLayout small)
    (target : QuantumLayout large) (position : Fin small ↪ Fin large)
    (dimensions : ∀ index,
      (source.wire index).dimension = (target.wire (position index)).dimension)
    {gates : GateModel} {oracles : OracleModel}
    (forward inverse : UnitaryCircuit gates oracles source)
    (environment : oracles.Interpretation)
    (actual : inverse.matrix environment = star (forward.matrix environment)) :
    (placeAt source target position dimensions inverse).matrix environment =
      star ((placeAt source target position dimensions forward).matrix environment) := by
  rw [placeAt_matrix, placeAt_matrix, actual, operatorAt_star]

/-- Prefix extension retains the adjoint matrix beside its original complete suffix. -/
lemma onBinaryPrefix_matrix_star {gates : GateModel} {oracles : OracleModel}
    {width : Nat} (suffixWidth : Nat)
    (forward inverse : UnitaryCircuit gates oracles (QubitLayout.canonical width).toQuantum)
    (environment : oracles.Interpretation)
    (actual : inverse.matrix environment = star (forward.matrix environment)) :
    (onBinaryPrefix suffixWidth inverse).matrix environment =
      star ((onBinaryPrefix suffixWidth forward).matrix environment) := by
  unfold onBinaryPrefix
  erw [embed_matrix, embed_matrix, actual,
    QuantumLayout.Embedding.embedding_liftOperator_star]
  rfl

/-- Suffix extension retains the adjoint matrix beside its original complete prefix. -/
lemma onBinarySuffix_matrix_star {gates : GateModel} {oracles : OracleModel}
    {width : Nat} (prefixWidth : Nat)
    (forward inverse : UnitaryCircuit gates oracles (QubitLayout.canonical width).toQuantum)
    (environment : oracles.Interpretation)
    (actual : inverse.matrix environment = star (forward.matrix environment)) :
    (onBinarySuffix prefixWidth inverse).matrix environment =
      star ((onBinarySuffix prefixWidth forward).matrix environment) := by
  unfold onBinarySuffix
  erw [embed_matrix, embed_matrix]
  erw [relabel_matrix, relabel_matrix, actual,
    QuantumLayout.Embedding.embedding_liftOperator_star]
  rfl

end

end QuantumAlg.UnitaryCircuit
