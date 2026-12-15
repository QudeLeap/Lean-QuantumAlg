/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all
  QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Template.Resources.Polynomial
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Signed.Resources

/-! # Independent linear bounds for the actual fused signed arithmetic traversals -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ArithmeticSigned

noncomputable section
open EncodedBit WindowLookup NumberTheory.SharedEEA

private lemma top_length (width : Nat) (kind : ArithmeticTop.Kind) (index : Nat) :
    (ArithmeticTop.source width kind index).length ≤ 1 := by
  by_cases within : index < width + 3 <;> by_cases positive : 0 < index <;>
    cases kind <;> simp [ArithmeticTop.source, within, positive]

private lemma payload_bounds (width : Nat) (kind : ArithmeticTop.Kind) (index : Nat) :
    ((ArithmeticTemplate.source width (stage kind) index).map GateSpec.cnotMultiplicity).sum +
          4 * ((ArithmeticTemplate.source width (stage kind) index).map
            GateSpec.toffoliMultiplicity).sum +
          ((ArithmeticTop.source width kind index).map GateSpec.cnotMultiplicity).sum +
          4 * ((ArithmeticTop.source width kind index).map GateSpec.toffoliMultiplicity).sum ≤
        15 ∧
      ((ArithmeticTemplate.source width (stage kind) index).map GateSpec.xMultiplicity).sum + 1 +
          ((ArithmeticTop.source width kind index).map GateSpec.xMultiplicity).sum ≤ 4 ∧
      ((ArithmeticTemplate.source width (stage kind) index).map GateSpec.dirtyControlCount).sum +
          1 + ((ArithmeticTop.source width kind index).map GateSpec.dirtyControlCount).sum ≤
        13 := by
  have source := ArithmeticTemplate.source_bounds width (stage kind) index
  have length := top_length width kind index
  have cnot := ArithmeticTemplate.sum_weight GateSpec.cnotMultiplicity 1
    (fun gate => by cases gate <;> simp [GateSpec.cnotMultiplicity])
    (ArithmeticTop.source width kind index)
  have toffoli := ArithmeticTemplate.sum_weight GateSpec.toffoliMultiplicity 1
    (fun gate => by cases gate <;> simp [GateSpec.toffoliMultiplicity])
    (ArithmeticTop.source width kind index)
  have single := ArithmeticTemplate.sum_weight GateSpec.xMultiplicity 1
    (fun gate => by cases gate <;> simp [GateSpec.xMultiplicity])
    (ArithmeticTop.source width kind index)
  have dirty := ArithmeticTemplate.sum_weight GateSpec.dirtyControlCount 4
    (fun gate => by cases gate <;> simp [GateSpec.dirtyControlCount])
    (ArithmeticTop.source width kind index)
  omega

private lemma signed_toffoli (width : Nat) (kind : ArithmeticTop.Kind) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (program width kind).eventCost ≤ 17 * 2 ^ ScanMetadata.addressWidth width := by
  rw [program_toffoli_count]
  have forks := SelectorTrie.forks_add_one_le_pow (ArithmeticTemplate.tree width)
  have leaves := SelectorTrie.leafSum_le_pow (ArithmeticTemplate.tree width) _ 15
    (fun label => (payload_bounds width kind label.val).1)
  omega

private lemma signed_cnot (width : Nat) (kind : ArithmeticTop.Kind) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (program width kind).eventCost ≤ 5 * 2 ^ ScanMetadata.addressWidth width := by
  rw [program_cnot_count]
  have forks := SelectorTrie.forks_add_one_le_pow (ArithmeticTemplate.tree width)
  have leaves := SelectorTrie.leafSum_le_pow (ArithmeticTemplate.tree width) _ 4
    (fun label => (payload_bounds width kind label.val).2.1)
  omega

private lemma signed_single (width : Nat) (kind : ArithmeticTop.Kind) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (program width kind).eventCost ≤ 2 * 2 ^ ScanMetadata.addressWidth width := by
  rw [program_single_count]
  have forks := SelectorTrie.forks_add_one_le_pow (ArithmeticTemplate.tree width)
  have leaves := SelectorTrie.leafSum_le_pow (ArithmeticTemplate.tree width)
    (fun _ => 0) 0 (fun _ => le_rfl)
  omega

lemma signed_card (width : Nat) (kind : ArithmeticTop.Kind) :
    (program width kind).eventCost.card ≤ 96 * (width + 1) := by
  rw [AlgorithmGate.algorithmGate_unitaryEventCost_card]
  have first := signed_toffoli width kind
  have second := signed_cnot width kind
  have third := signed_single width kind
  have power := ArithmeticTemplate.power_address width
  omega

lemma signed_time (width : Nat) (kind : ArithmeticTop.Kind) :
    (program width kind).evaluatedEventDepth Resource.Event.quantumDuration ≤
      72 * (width + 1) := by
  rw [program_quantumTime]
  have forks := SelectorTrie.forks_add_one_le_pow (ArithmeticTemplate.tree width)
  have leaves := SelectorTrie.leafSum_le_pow (ArithmeticTemplate.tree width) _ 13
    (fun label => (payload_bounds width kind label.val).2.2)
  have power := ArithmeticTemplate.power_address width
  omega

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ArithmeticSigned
