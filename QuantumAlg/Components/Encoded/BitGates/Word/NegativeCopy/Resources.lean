/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.Word.NegativeCopy
import all QuantumAlg.Components.Encoded.BitGates.QuantumTime

/-! # Exact native resources of the same complete-width negative copy -/

namespace QuantumAlg.EncodedBit.Word.NegativeCopy

noncomputable section

open GateSpec

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
variable (ports : Layout encoding width)

private lemma copy_x_sum :
    ((ports.source.xorIntoGates ports.target
      (fun index => ports.sourceTarget index index)).map xMultiplicity).sum = 0 := by
  apply List.sum_eq_zero
  intro value present
  obtain ⟨gate, gatePresent, rfl⟩ := List.mem_map.mp present
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp gatePresent
  rfl

private lemma copy_dirty_sum : ((copyGates ports).map dirtyControlCount).sum = width := by
  simp [copyGates, xorIntoGates, List.sum_ofFn, dirtyControlCount]

lemma gates_native_sums :
    ((gates ports).map toffoliMultiplicity).sum = width ∧
      ((gates ports).map cnotMultiplicity).sum = 0 ∧
      ((gates ports).map xMultiplicity).sum = 2 := by
  simp only [gates, choiceGates, List.map_append, List.sum_append,
    List.map_cons, List.sum_cons, listWithDirtyControl_toffoliMultiplicity_sum,
    listWithDirtyControl_cnotMultiplicity_sum, listWithDirtyControl_xMultiplicity_sum,
    copyGates, xorIntoGates_cnotMultiplicity_sum, xorIntoGates_toffoliMultiplicity_sum,
    copy_x_sum, List.map_nil, List.sum_nil,
    toffoliMultiplicity, cnotMultiplicity, xMultiplicity]
  exact ⟨by omega, rfl, True.intro⟩

lemma gates_length : (gates ports).length = width + 2 := by
  simp only [gates, choiceGates, List.length_append, List.length_cons,
    listWithDirtyControl_length, copy_dirty_sum, List.map_nil, List.sum_nil]
  omega

lemma program_toffoli_count (physical : QubitLayout encoding.width) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (program ports physical).eventCost = width :=
  (programList_toffoli_count_eq_sum physical .empty _).trans (gates_native_sums ports).1

lemma program_cnot_count (physical : QubitLayout encoding.width) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (program ports physical).eventCost = 0 :=
  (programList_cnot_count_eq_sum physical .empty _).trans (gates_native_sums ports).2.1

lemma program_x_count (physical : QubitLayout encoding.width) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (program ports physical).eventCost = 2 :=
  (programList_x_count_eq_sum physical .empty _).trans (gates_native_sums ports).2.2

lemma program_quantumTime (physical : QubitLayout encoding.width) :
    (program ports physical).evaluatedEventDepth Resource.Event.quantumDuration = width + 2 :=
  (programList_quantumTime physical .empty _).trans (gates_length ports)

end

end QuantumAlg.EncodedBit.Word.NegativeCopy
