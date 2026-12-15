/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.GateModel.Algorithm.Adjoint
public import QuantumAlg.Core.Base.UnitaryCircuit.Size
import all QuantumAlg.Components.GateModel.Algorithm.Adjoint
import all QuantumAlg.Core.Base.UnitaryCircuit.Adjoint
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition

/-!
# Complete syntax bound for actual oracle-free native adjoints

Native inverse gates each retain one leaf. Every stored constructor remains
counted. An indexed product expands to the actual reversed list and gains
sequential nodes; the bound explicitly includes those nodes. No equality of
arbitrary forward and inverse syntax sizes is asserted.
-/

namespace QuantumAlg.AlgorithmGate

open scoped BigOperators

noncomputable section

private lemma reverseWords_size {gates : GateModel} {oracles : OracleModel}
    {count : Nat} {layout : QuantumLayout count}
    (words : List (UnitaryCircuit gates oracles layout)) :
    (UnitaryCircuit.reverseWords words).size =
      1 + (words.map fun word => word.size).sum + words.length := by
  induction words with
  | nil => rfl
  | cons word rest ih =>
      change 1 + (UnitaryCircuit.reverseWords rest).size + word.size =
        1 + (word.size + (rest.map fun item => item.size).sum) + (rest.length + 1)
      rw [ih]
      omega

private lemma inverseSequence_size_le (oracles : OracleModel)
    {count : Nat} {layout : QuantumLayout count}
    (sequence : UnitarySequence model .empty layout) :
    (UnitaryCircuit.inverseSequence (oracleFreeAdjoints oracles) sequence).circuit.size + 1 ≤
      2 * sequence.size := by
  induction sequence with
  | id => exact Nat.le_refl _
  | leaf leaf =>
      cases leaf with
      | gate application => exact Nat.le_refl _
      | oracle application =>
          exact False.elim
            (OracleModel.Occurrence.no_empty_oracle_occurrence application.occurrence)
  | seq left right leftIH rightIH =>
      change 1 +
        (UnitaryCircuit.inverseSequence (oracleFreeAdjoints oracles) right).circuit.size +
        (UnitaryCircuit.inverseSequence (oracleFreeAdjoints oracles) left).circuit.size + 1 ≤
        2 * (1 + left.size + right.size)
      omega
  | embed placement body bodyIH =>
      change 1 +
        (UnitaryCircuit.inverseSequence (oracleFreeAdjoints oracles) body).circuit.size + 1 ≤
        2 * (1 + body.size)
      omega
  | parallel left right leftPlacement rightPlacement disjoint leftIH rightIH =>
      change 1 +
        (UnitaryCircuit.inverseSequence (oracleFreeAdjoints oracles) right).circuit.size +
        (UnitaryCircuit.inverseSequence (oracleFreeAdjoints oracles) left).circuit.size + 1 ≤
        2 * (1 + left.size + right.size)
      omega
  | iterate repetitions body bodyIH =>
      change 1 +
        (UnitaryCircuit.inverseSequence (oracleFreeAdjoints oracles) body).circuit.size + 1 ≤
        2 * (1 + body.size)
      omega
  | indexedProduct label steps start step startIH stepIH =>
      change ((UnitaryCircuit.reverseWords (List.ofFn fun index =>
        (UnitaryCircuit.inverseSequence (oracleFreeAdjoints oracles) (step index)).circuit)).seq
          (UnitaryCircuit.inverseSequence (oracleFreeAdjoints oracles) start).circuit).size + 1 ≤
        2 * (1 + start.size + ∑ index, (step index).size)
      rw [UnitaryCircuit.unitaryCircuit_seq_size, reverseWords_size,
        List.map_ofFn, List.sum_ofFn, List.length_ofFn]
      simp only [Function.comp_apply]
      have summed :
          (∑ index, (UnitaryCircuit.inverseSequence (oracleFreeAdjoints oracles)
            (step index)).circuit.size) + steps ≤ 2 * ∑ index, (step index).size := by
        have bounded := Finset.sum_le_sum (fun index (_ : index ∈ Finset.univ) => stepIH index)
        simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Nat.nsmul_eq_mul, Nat.mul_one, ← Finset.mul_sum] using bounded
      omega
  | macroCall name body bodyIH =>
      change 1 +
        (UnitaryCircuit.inverseSequence (oracleFreeAdjoints oracles) body).circuit.size + 1 ≤
        2 * (1 + body.size)
      omega

/-- The generated inverse includes all actual reversal nodes and needs no extra oracle grant. -/
public lemma oracleFreeAdjoints_size_le (oracles : OracleModel)
    {count : Nat} {layout : QuantumLayout count}
    (source : UnitaryCircuit model .empty layout) :
    (source.dagger (oracleFreeAdjoints oracles)).size + 1 ≤ 2 * source.size :=
  inverseSequence_size_le oracles source.sequence

end

end QuantumAlg.AlgorithmGate
