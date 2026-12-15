/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Carry.Selection
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Native.Record.Resources

/-!
# Full execution and exact resources of the same runtime carry path

The same Store supplies every bit, and a single chronological record witnesses
the complete execution equation, ordered native events and dependency evaluation.
Forward, reversed and clean-low calls retain the original carry constructors;
no extra clean-state, normalization or external-reference hypothesis is used.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Carry

noncomputable section

open Execution EncodedBit

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

private lemma row_record_resources (backward : Bool) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (index : Fin width)
    (arms : Bool → List (GateSpec encoding)) :
    ∃ record, NativeRecordResources (oracles := oracles) (operations := operations)
      (services := services) physical sameWires
        (row backward physical sameWires source index (arms true) (arms false))
        (fun store => orderedWord backward (arms ((storedWord source store).getLsbD index.val)))
        record := by
  have chosen (bit : Bool) : (if bit then arms true else arms false) = arms bit := by
    cases bit <;> rfl
  refine ⟨fun store => (bitRecord physical sameWires source index
    (orderedWord backward (arms true)) (orderedWord backward (arms false)) store).2, ?_⟩
  simpa only [row, selected_row, chosen] using
    nativeRecordResources_bit (oracles := oracles) (operations := operations) (services := services)
      physical sameWires source index
      (orderedWord backward (arms true)) (orderedWord backward (arms false))

private lemma resources_of_word_eq (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    {code : Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false}
    {first second : Store ctx → List (GateSpec encoding)}
    (actual : ∃ record, NativeRecordResources physical sameWires code first record)
    (same : first = second) :
    ∃ record, NativeRecordResources physical sameWires code second record := by
  cases same
  exact actual

private lemma ordered_record_resources (backward : Bool) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (first second : Circuit (.quantum AlgorithmGate.model oracles operations services)
      ctx ctx false) (firstWord secondWord : Store ctx → List (GateSpec encoding))
    (firstEquation : ∃ record, NativeRecordResources physical sameWires first
      (fun store => orderedWord backward (firstWord store)) record)
    (secondEquation : ∃ record, NativeRecordResources physical sameWires second
      (fun store => orderedWord backward (secondWord store)) record) :
    ∃ record, NativeRecordResources physical sameWires (orderedCode backward first second)
      (fun store => orderedWord backward (firstWord store ++ secondWord store)) record := by
  obtain ⟨firstRecord, firstActual⟩ := firstEquation
  obtain ⟨secondRecord, secondActual⟩ := secondEquation
  cases backward
  · exact ⟨fun store => (firstRecord store, secondRecord store),
      nativeRecordResources_seq physical sameWires first second firstWord secondWord
        firstRecord secondRecord firstActual secondActual⟩
  · change ∃ record, NativeRecordResources physical sameWires (second.seq first)
      (fun store => (firstWord store ++ secondWord store).reverse) record
    have actual := nativeRecordResources_seq physical sameWires second first
      (fun store => orderedWord true (secondWord store))
      (fun store => orderedWord true (firstWord store))
      secondRecord firstRecord secondActual firstActual
    apply resources_of_word_eq physical sameWires (code := second.seq first)
      (first := fun store => orderedWord true (secondWord store) ++
        orderedWord true (firstWord store))
      ⟨fun store => (secondRecord store, firstRecord store), actual⟩
    funext store
    exact List.reverse_append.symm

private lemma resources_of_code_eq (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    {first second : Circuit (.quantum AlgorithmGate.model oracles operations services)
      ctx ctx false} {word : Store ctx → List (GateSpec encoding)}
    (actual : ∃ record, NativeRecordResources physical sameWires first word record)
    (same : first = second) :
    ∃ record, NativeRecordResources physical sameWires second word record := by
  cases same
  exact actual

private lemma optional_record_resources (omitted backward : Bool)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (body : Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false)
    (word : Store ctx → List (GateSpec encoding))
    (actual : ∃ record, NativeRecordResources physical sameWires body
      (fun store => orderedWord backward (word store)) record) :
    ∃ record, NativeRecordResources physical sameWires
      (if omitted then
        Circuit.id (model := .quantum AlgorithmGate.model oracles operations services)
          (allowAllocation := false) ctx else body)
      (fun store => orderedWord backward (if omitted then [] else word store)) record := by
  cases omitted
  · exact actual
  · cases backward <;>
      exact ⟨fun _ => (), nativeRecordResources_id physical sameWires⟩

/-- The actual carry path retains its full matrix, exact events and arbitrary-duration depth. -/
lemma code_record_resources (cleanLow backward : Bool) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) :
    ∀ {length : Nat} (layout : CarryLayout encoding length) (within : length ≤ width),
      ∃ record, NativeRecordResources (oracles := oracles) (operations := operations)
        (services := services) physical sameWires
        (code cleanLow backward physical sameWires source layout within)
        (fun store => orderedWord backward (selectedWord cleanLow (storedWord source store) layout))
        record := by
  intro length
  induction length with
  | zero =>
      intro layout within
      refine ⟨fun _ => (), ?_⟩
      simpa only [code, selectedWord, orderedWord, List.reverse_nil, ite_self] using
        nativeRecordResources_id (oracles := oracles) (operations := operations)
          (services := services) physical sameWires
  | succ length induction =>
      intro layout within
      have topActual := row_record_resources (oracles := oracles) (operations := operations)
        (services := services) backward physical sameWires source (position within) (top layout)
      by_cases positive : 0 < length
      · have lowerActual := induction layout.lower (by omega : length ≤ width)
        have lastActual := row_record_resources (oracles := oracles) (operations := operations)
          (services := services) backward physical sameWires source (position within)
          (fun bit => ascending layout bit positive)
        have firstActual := optional_record_resources (cleanLow && decide (length ≤ 1)) backward
          physical sameWires
          (row backward physical sameWires source (position within)
            (descending layout true positive) (descending layout false positive))
          (fun store => descending layout ((storedWord source store).getLsbD length) positive)
          (row_record_resources (oracles := oracles) (operations := operations)
            (services := services) backward physical sameWires source (position within)
            (fun bit => descending layout bit positive))
        have tailActual := ordered_record_resources backward physical sameWires _ _ _ _
          topActual lastActual
        have restActual := ordered_record_resources backward physical sameWires _ _ _ _
          lowerActual tailActual
        have allActual := ordered_record_resources backward physical sameWires _ _ _ _
          firstActual restActual
        have transported := resources_of_code_eq physical sameWires allActual
          (second := code cleanLow backward physical sameWires source layout within) (by
            symm
            rw [code, dite_eq_left positive])
        apply resources_of_word_eq physical sameWires transported
        funext store
        conv_rhs => rw [selectedWord, dite_eq_left positive]
        simp only [position, List.append_assoc]
      · have lowActual := row_record_resources (oracles := oracles) (operations := operations)
          (services := services) backward physical sameWires source ⟨0, by omega⟩ (low layout)
        have allActual := ordered_record_resources backward physical sameWires _ _ _ _
          topActual lowActual
        have transported := resources_of_code_eq physical sameWires allActual
          (second := code cleanLow backward physical sameWires source layout within) (by
            symm
            rw [code, dite_eq_right positive])
        apply resources_of_word_eq physical sameWires transported
        funext store
        conv_rhs => rw [selectedWord, dite_eq_right positive]
        rfl

/-- Ordinary carry retains the full original word and its same-path events and depth. -/
lemma ordinary_record_resources (backward : Bool) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) {length : Nat}
    (layout : CarryLayout encoding length) (within : length ≤ width) :
    ∃ record, NativeRecordResources (oracles := oracles) (operations := operations)
      (services := services) physical sameWires
      (code false backward physical sameWires source layout within)
      (fun store => orderedWord backward
        (layout.gates ((storedWord source store).setWidth length))) record := by
  simpa only [selectedWord_ordinary] using
    code_record_resources (oracles := oracles) (operations := operations) (services := services)
      false backward physical sameWires source layout within

/-- Clean-low carry retains the exact omitted row, full operator and same-path resources. -/
lemma clean_record_resources (backward : Bool) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) {length : Nat}
    (layout : CarryLayout encoding length) (within : length ≤ width) :
    ∃ record, NativeRecordResources (oracles := oracles) (operations := operations)
      (services := services) physical sameWires
      (code true backward physical sameWires source layout within)
      (fun store => orderedWord backward
        (layout.cleanLowGates ((storedWord source store).setWidth length))) record := by
  simpa only [selectedWord_clean] using
    code_record_resources (oracles := oracles) (operations := operations) (services := services)
      true backward physical sameWires source layout within

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Carry
