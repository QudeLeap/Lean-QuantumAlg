/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Geometry.Validity.Positive
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Template.Resources.Polynomial

/-! # Independent bounds for both actual finite low and high validity trees -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.GeometryValidity

noncomputable section
open EncodedBit WindowLookup NumberTheory.SharedEEA

private lemma tree_coordinate (width : Nat) (tree : SelectorTrie (ScanMetadata.addressWidth width))
    (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate coordinate)
      ((frame width).program (QubitLayout.canonical _) .empty (callback width) tree).eventCost ≤
        3 * 2 ^ ScanMetadata.addressWidth width := by
  have native : GateSpec.event .empty (leafGate width) = .gate .cnot := rfl
  rw [SelectorFrame.program_event_count]
  simp only [callback, GateSpec.program_eventCost, native, ResourcePool.count_singleton]
  have forks := SelectorTrie.forks_add_one_le_pow tree
  have leaves := SelectorTrie.leafSum_le_pow tree
    (fun _ => if (.gate .cnot : Resource.Event (.quantum AlgorithmGate.model .empty)) =
      .gate coordinate then 1 else 0) 1 (fun _ => by split_ifs <;> omega)
  cases coordinate <;> simp only [selectorForkCount] at * <;> simp at * <;> omega

private lemma tree_card (width : Nat) (tree : SelectorTrie (ScanMetadata.addressWidth width)) :
    ((frame width).program (QubitLayout.canonical _) .empty (callback width) tree).eventCost.card ≤
      36 * (width + 1) := by
  rw [AlgorithmGate.algorithmGate_unitaryEventCost_card]
  have first := tree_coordinate width tree .singleQubit
  have second := tree_coordinate width tree .cnot
  have third := tree_coordinate width tree .toffoli
  have power := ArithmeticTemplate.power_address width
  omega

private lemma tree_time (width : Nat) (tree : SelectorTrie (ScanMetadata.addressWidth width)) :
    ((frame width).program (QubitLayout.canonical _) .empty
      (callback width) tree).evaluatedEventDepth
      Resource.Event.quantumDuration ≤ 36 * (width + 1) := by
  rw [SelectorFrame.program_quantumTime]
  change 5 * tree.forks + tree.leafSum (fun _ => 1) ≤ _
  have forks := SelectorTrie.forks_add_one_le_pow tree
  have leaves := SelectorTrie.leafSum_le_pow tree (fun _ => 1) 1 (fun _ => le_rfl)
  have power := ArithmeticTemplate.power_address width
  omega

lemma full_card (width : Nat) :
    (fullProgram width).eventCost.card ≤ 2 + 72 * (width + 1) := by
  have first := tree_card width (tree width)
  have second := tree_card width (highTree width)
  have mask : ((maskGate width).program (QubitLayout.canonical _) .empty).eventCost.card = 1 := rfl
  simp only [fullProgram, negativeProgram, UnitaryCircuit.seq_eventCost, Multiset.card_add,
    mask]
  change 1 + ((program width).eventCost.card + 1) + (highProgram width).eventCost.card ≤ _
  exact (Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_right first 1) 1) second).trans_eq
    (by ring)

lemma full_time (width : Nat) :
    (fullProgram width).evaluatedEventDepth Resource.Event.quantumDuration ≤
      2 + 72 * (width + 1) := by
  have first := tree_time width (tree width)
  have second := tree_time width (highTree width)
  have mask : ((maskGate width).program (QubitLayout.canonical _) .empty).evaluatedEventDepth
      Resource.Event.quantumDuration = 1 := rfl
  simp only [fullProgram, negativeProgram, UnitaryCircuit.evaluatedEventDepth_seq, mask]
  change 1 + ((program width).evaluatedEventDepth Resource.Event.quantumDuration + 1) +
    (highProgram width).evaluatedEventDepth Resource.Event.quantumDuration ≤ _
  exact (Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_right first 1) 1) second).trans_eq
    (by ring)

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.GeometryValidity
