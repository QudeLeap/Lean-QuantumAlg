/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Carry.Resources
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Comparison.Program

/-!
# Exact full-state and resource records of the original comparison

The same five native factors retain their chronological paths, ordered events
and arbitrary-duration dependency evaluation. The actual zero-test bit selects
identity or that unchanged full word; both semantic and resource conclusions
refer to the identical record of the existing circuit.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Comparison

noncomputable section

open Execution EncodedBit

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

/-- The original five factors retain one full execution record and its exact events and depth. -/
lemma activeCode_record_resources (layout : Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (negative : CInputRef ctx (.unsignedWord width)) :
    ∃ record, NativeRecordResources (oracles := oracles) (operations := operations)
      (services := services) physical sameWires (activeCode layout wide physical sameWires negative)
      (fun store => activeWord layout wide (storedWord negative store)) record := by
  obtain ⟨fullRecord, fullActual⟩ := Carry.clean_record_resources (oracles := oracles)
    (operations := operations) (services := services) false physical sameWires negative
      (layout.comparisonLayout wide) le_rfl
  obtain ⟨lowerRecord, lowerActual⟩ := Carry.clean_record_resources (oracles := oracles)
    (operations := operations) (services := services) true physical sameWires negative
      (layout.comparisonLowerLayout wide) (by omega)
  have restoreActual := nativeRecordResources_fixed (oracles := oracles) (operations := operations)
    (services := services) physical sameWires layout.activePairGates
  have flagActual := nativeRecordResources_fixed (oracles := oracles) (operations := operations)
    (services := services) physical sameWires (flagGates layout)
  have lastActual := nativeRecordResources_seq physical sameWires _ _ _ _ _ _
    flagActual restoreActual
  have lowerTail := nativeRecordResources_seq physical sameWires _ _ _ _ _ _ lowerActual lastActual
  have fullTail := nativeRecordResources_seq physical sameWires _ _ _ _ _ _ fullActual lowerTail
  have complete := nativeRecordResources_seq physical sameWires _ _ _ _ _ _ restoreActual fullTail
  refine ⟨fun store => ((), fullRecord store, lowerRecord store, (), ()), ?_⟩
  dsimp only [Carry.orderedWord] at complete
  simpa only [Bool.false_eq_true, ite_false, ite_true, activeCode, activeWord,
    BitVec.setWidth_eq, List.append_assoc] using complete

/-- The actual zero test preserves the same complete record and its ordered native resources. -/
lemma code_record_resources (layout : Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (negative : CInputRef ctx (.unsignedWord width)) (isZero : CInputRef ctx .bit) :
    ∃ record, NativeRecordResources (oracles := oracles) (operations := operations)
      (services := services) physical sameWires
      (code layout wide physical sameWires negative isZero)
      (fun store => if (store.read isZero).toBool then []
        else activeWord layout wide (storedWord negative store)) record := by
  obtain ⟨activeRecord, activeActual⟩ := activeCode_record_resources (oracles := oracles)
    (operations := operations) (services := services) layout wide physical sameWires negative
  exact ⟨_, nativeRecordResources_ifBit physical sameWires isZero _ _ _ _ _ _
    (nativeRecordResources_id physical sameWires) activeActual⟩

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Comparison
