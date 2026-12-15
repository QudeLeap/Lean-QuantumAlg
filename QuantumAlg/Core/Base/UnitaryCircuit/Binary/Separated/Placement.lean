/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Middle
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Prefix
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Separated
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Suffix
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Width
import all QuantumAlg.Core.Base.UnitaryCircuit.Physical
import all QuantumAlg.Core.Base.UnitaryCircuit.Placement.Composition

/-! # The existing separated binary word has the same matrix at its two physical ports -/

namespace QuantumAlg.UnitaryCircuit

noncomputable section

private abbrev binaryLayout (width : Nat) :=
  (QuantumSignature.qubits width).canonicalPlacement.layout

private lemma prefix_operatorAt {gates : GateModel} {oracles : OracleModel}
    {width : Nat} (extra : Nat) (body : UnitaryCircuit gates oracles (binaryLayout width))
    (environment : oracles.Interpretation) :
    (onBinaryPrefix extra body).matrix environment =
      operatorAt (binaryLayout width) (binaryLayout (width + extra))
        (binaryPrefixEmbedding width extra).position (fun _ => rfl) (body.matrix environment) := by
  rw [onBinaryPrefix, embed_matrix]
  exact operatorAt_of_embedding _ _ (binaryPrefixEmbedding width extra) _ _

private lemma suffix_operatorAt {gates : GateModel} {oracles : OracleModel}
    {width : Nat} (extra : Nat) (body : UnitaryCircuit gates oracles (binaryLayout width))
    (environment : oracles.Interpretation) :
    (onBinarySuffix extra body).matrix environment =
      operatorAt (binaryLayout width) (binaryLayout (extra + width))
        (binarySuffixEmbedding extra width).position (fun _ => rfl) (body.matrix environment) := by
  rw [onBinarySuffix, embed_matrix, relabel_matrix]
  exact operatorAt_of_relabel _ _ (binarySuffixShift extra)
    (binarySuffixEmbedding extra width) _ _

private lemma middle_operatorAt {gates : GateModel} {oracles : OracleModel}
    {first last : Nat} (extra : Nat) (body : UnitaryCircuit gates oracles
      (binaryLayout (first + last))) (environment : oracles.Interpretation) :
    (onBinaryMiddle (leftWidth := first) (rightWidth := last) extra body).matrix environment =
      operatorAt (binaryLayout (first + last)) (binaryLayout (first + extra + last))
        (binaryMiddleEmbedding first extra last).position (fun _ => rfl)
        (body.matrix environment) := by
  rw [onBinaryMiddle, embed_matrix, relabel_matrix]
  exact operatorAt_of_relabel _ _ (binaryMiddleShift first extra)
    (binaryMiddleEmbedding first extra last) _ _

private def separatedPorts {width : Nat} (left right : Fin width) (before : left < right) :
    Fin 2 ↪ Fin width where
  toFun := ![left, right]
  inj' := by
    intro first second same
    fin_cases first <;> fin_cases second <;> simp_all [ne_of_lt before, ne_of_gt before]

private lemma cast_binary_operatorAt {gates : GateModel} {oracles : OracleModel}
    {small old new : Nat} (equal : old = new)
    (body : UnitaryCircuit gates oracles (binaryLayout old))
    (ports : Fin small ↪ Fin old) (destination : Fin small ↪ Fin new)
    (addresses : ∀ index, (ports index).val = (destination index).val)
    (operator : UnitaryOperator (binaryLayout small).register)
    (environment : oracles.Interpretation)
    (actual : body.matrix environment =
      operatorAt (binaryLayout small) (binaryLayout old) ports (fun _ => rfl) operator) :
    (body.castQubitWidth equal).matrix environment =
      operatorAt (binaryLayout small) (binaryLayout new) destination (fun _ => rfl) operator := by
  subst new
  have same : ports = destination := by
    apply Function.Embedding.ext
    intro index
    exact Fin.ext (addresses index)
  subst destination
  exact actual

/-- The old middle, suffix and prefix place its actual word on exactly the original two wires. -/
lemma onBinarySeparated_matrix_operatorAt {gates : GateModel} {oracles : OracleModel}
    {width : Nat} (left right : Fin width) (before : left.val < right.val)
    (body : UnitaryCircuit gates oracles (binaryLayout 2)) (environment : oracles.Interpretation) :
    (onBinarySeparated left right before body).matrix environment =
      operatorAt (binaryLayout 2) (binaryLayout width) (separatedPorts left right before)
        (fun _ => rfl) (body.matrix environment) := by
  let between := right.val - left.val - 1
  let after := width - right.val - 1
  let ports := ((binaryMiddleEmbedding 1 between 1).position.trans
    (binarySuffixEmbedding left.val (1 + between + 1)).position).trans
      (binaryPrefixEmbedding (left.val + (1 + between + 1)) after).position
  unfold onBinarySeparated
  apply cast_binary_operatorAt _ _ ports
  · intro index
    fin_cases index
    · change left.val + (binaryMiddleIndex 1 between 0) = left.val
      simp [binaryMiddleIndex]
    · change left.val + (binaryMiddleIndex 1 between 1) = right.val
      simp only [binaryMiddleIndex, lt_self_iff_false, ↓reduceIte, between]
      omega
  · rw [prefix_operatorAt, suffix_operatorAt, middle_operatorAt,
      operatorAt_compose, operatorAt_compose]
    rfl

end

end QuantumAlg.UnitaryCircuit
