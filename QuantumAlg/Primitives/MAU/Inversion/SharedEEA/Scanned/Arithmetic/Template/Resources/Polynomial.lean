/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Template.Resources
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Selection.Resources
import all QuantumAlg.Components.GateModel.Algorithm.Resources
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Bounds

/-! # Independent linear native bounds of each actual streamed TTK stage -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ArithmeticTemplate

noncomputable section
open EncodedBit WindowLookup NumberTheory.SharedEEA

private lemma source_length (width : Nat) (stage : ArithmeticTemplate.Stage) (index : Nat) :
    (ArithmeticTemplate.source width stage index).length ≤ 2 := by
  by_cases within : index < width + 3 <;>
    by_cases positive : 0 < index <;>
    by_cases internal : 2 ≤ index <;>
    cases stage <;>
    simp [ArithmeticTemplate.source, ArithmeticTemplate.nativeWords, within, positive, internal]

private lemma sum_weight {Data : Type} {encoding : BinaryLabelEncoding Data}
    (weight : GateSpec encoding → Nat) (bound : Nat) (bounded : ∀ gate, weight gate ≤ bound)
    (body : List (GateSpec encoding)) :
    (body.map weight).sum ≤ bound * body.length := by
  induction body with
  | nil => exact Nat.zero_le _
  | cons gate rest ih =>
      simpa only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one,
        Nat.add_comm (bound * rest.length) bound] using Nat.add_le_add (bounded gate) ih

private lemma source_bounds (width : Nat) (stage : ArithmeticTemplate.Stage) (index : Nat) :
    ((ArithmeticTemplate.source width stage index).map GateSpec.cnotMultiplicity).sum +
          4 * ((ArithmeticTemplate.source width stage index).map GateSpec.toffoliMultiplicity).sum ≤
        10 ∧
      ((ArithmeticTemplate.source width stage index).map GateSpec.xMultiplicity).sum + 1 ≤ 3 ∧
      ((ArithmeticTemplate.source width stage index).map GateSpec.dirtyControlCount).sum + 1 ≤
        9 := by
  have cnot := sum_weight GateSpec.cnotMultiplicity 1
    (fun gate => by cases gate <;> simp [GateSpec.cnotMultiplicity])
    (ArithmeticTemplate.source width stage index)
  have toffoli := sum_weight GateSpec.toffoliMultiplicity 1
    (fun gate => by cases gate <;> simp [GateSpec.toffoliMultiplicity])
    (ArithmeticTemplate.source width stage index)
  have single := sum_weight GateSpec.xMultiplicity 1
    (fun gate => by cases gate <;> simp [GateSpec.xMultiplicity])
    (ArithmeticTemplate.source width stage index)
  have dirty := sum_weight GateSpec.dirtyControlCount 4
    (fun gate => by cases gate <;> simp [GateSpec.dirtyControlCount])
    (ArithmeticTemplate.source width stage index)
  have length := source_length width stage index
  omega

/-- Every actual source gate and retained selector fork contributes to this Toffoli bound. -/
lemma template_toffoli (width : Nat) (stage : ArithmeticTemplate.Stage) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (ArithmeticTemplate.program width stage).eventCost ≤
      12 * 2 ^ ScanMetadata.addressWidth width := by
  rw [ArithmeticTemplate.program_toffoli_count]
  have forks := SelectorTrie.forks_add_one_le_pow (ArithmeticTemplate.tree width)
  have leaves := SelectorTrie.leafSum_le_pow (ArithmeticTemplate.tree width) _ 10
    (fun label => (source_bounds width stage label.val).1)
  omega

/-- All retained payload and boundary instructions contribute to this CNOT bound. -/
lemma template_cnot (width : Nat) (stage : ArithmeticTemplate.Stage) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (ArithmeticTemplate.program width stage).eventCost ≤
      4 * 2 ^ ScanMetadata.addressWidth width := by
  rw [ArithmeticTemplate.program_cnot_count]
  have forks := SelectorTrie.forks_add_one_le_pow (ArithmeticTemplate.tree width)
  have leaves := SelectorTrie.leafSum_le_pow (ArithmeticTemplate.tree width) _ 3
    (fun label => (source_bounds width stage label.val).2.1)
  omega

/-- Every actual selector fork remains in the one-qubit allowance. -/
lemma template_single (width : Nat) (stage : ArithmeticTemplate.Stage) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (ArithmeticTemplate.program width stage).eventCost ≤
      2 * 2 ^ ScanMetadata.addressWidth width := by
  rw [ArithmeticTemplate.program_single_count]
  have forks := SelectorTrie.forks_add_one_le_pow (ArithmeticTemplate.tree width)
  have leaves := SelectorTrie.leafSum_le_pow (ArithmeticTemplate.tree width)
    (fun _ => 0) 0 (fun _ => le_rfl)
  omega

/-- The sum contains all three actual native gate coordinates. -/
lemma template_card (width : Nat) (stage : ArithmeticTemplate.Stage) :
    (ArithmeticTemplate.program width stage).eventCost.card ≤
      18 * 2 ^ ScanMetadata.addressWidth width := by
  rw [AlgorithmGate.algorithmGate_unitaryEventCost_card]
  have single := template_single width stage
  have cnot := template_cnot width stage
  have toffoli := template_toffoli width stage
  omega

/-- The actual complete selector traversal retains its native dependency duration. -/
lemma template_time (width : Nat) (stage : ArithmeticTemplate.Stage) :
    (ArithmeticTemplate.program width stage).evaluatedEventDepth Resource.Event.quantumDuration ≤
      14 * 2 ^ ScanMetadata.addressWidth width := by
  rw [ArithmeticTemplate.program_quantumTime]
  have forks := SelectorTrie.forks_add_one_le_pow (ArithmeticTemplate.tree width)
  have leaves := SelectorTrie.leafSum_le_pow (ArithmeticTemplate.tree width) _ 9
    (fun label => (source_bounds width stage label.val).2.2)
  omega

private lemma power_address (width : Nat) :
    2 ^ ScanMetadata.addressWidth width ≤ 4 * (width + 1) := by
  have power : 2 ^ width.size ≤ 2 * (width + 1) := by
    by_cases zero : width = 0
    · subst width; decide
    · exact (MAU.Inversion.SharedEEA.SelectionResources.power_size_le width (by omega)).trans
        (by omega)
  change 2 ^ (width.size + 1) ≤ _
  rw [Nat.pow_succ]
  omega

/-- The emitted native count has a linear envelope in the original public width. -/
lemma template_card_polynomial (width : Nat) (stage : ArithmeticTemplate.Stage) :
    (ArithmeticTemplate.program width stage).eventCost.card ≤ 72 * (width + 1) :=
  (template_card width stage).trans (by have power := power_address width; omega)

/-- Quantum duration has a linear envelope without any trajectory restriction. -/
lemma template_time_polynomial (width : Nat) (stage : ArithmeticTemplate.Stage) :
    (ArithmeticTemplate.program width stage).evaluatedEventDepth Resource.Event.quantumDuration ≤
      56 * (width + 1) :=
  (template_time width stage).trans (by have power := power_address width; omega)


end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ArithmeticTemplate
