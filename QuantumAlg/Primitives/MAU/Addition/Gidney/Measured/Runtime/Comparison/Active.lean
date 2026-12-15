/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Carry.Execution
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Reduction.Comparison.Gates

/-!
# The actual nonzero-threshold comparison body on a stored word

The supplied word contains the negative threshold. The circuit retains the
original helper Toffoli, full clean-low carry, reversed lower clean-low carry,
flag CNOT and helper-restoring Toffoli. Reading the word adds no quantum wire.
The paid threshold preparation and zero test are separate preceding instructions.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Comparison

noncomputable section

open Execution EncodedBit

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

/-- The same original flag CNOT follows the lower native uncomputation. -/
def flagGates (layout : Reduction.Layout encoding width) : List (GateSpec encoding) :=
  [.cnot (layout.clean 1) layout.flag
    (layout.wire_ne (by intro impossible; cases impossible))]

/-- The native word selected by a complete stored negative threshold. -/
def activeWord (layout : Reduction.Layout encoding width) (wide : 2 ≤ width)
    (negative : BitVec width) : List (GateSpec encoding) :=
  layout.activePairGates ++
    (layout.comparisonLayout wide).cleanLowGates negative ++
      ((layout.comparisonLowerLayout wide).cleanLowGates
        (negative.setWidth (width - 1))).reverse ++ flagGates layout ++ layout.activePairGates

/-- This body is exactly the original nonzero-threshold native comparison word. -/
lemma activeWord_original (layout : Reduction.Layout encoding width) (wide : 2 ≤ width)
    (threshold : BitVec width) (nonzero : threshold ≠ 0) :
    activeWord layout wide (-threshold) = layout.comparisonGates wide threshold := by
  rw [Reduction.Layout.comparisonGates, ite_eq_right nonzero]
  rfl

/-- The fixed five-factor program reads only the same actual stored negative threshold. -/
def activeCode (layout : Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (negative : CInputRef ctx (.unsignedWord width)) :
    Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false :=
  (Circuit.unitary (operations := operations) (classicalOracles := services)
    (allowAllocation := false)
    (native (oracles := oracles) physical sameWires layout.activePairGates)).seq
    ((Carry.code true false physical sameWires negative
      (layout.comparisonLayout wide) le_rfl).seq
      ((Carry.code true true physical sameWires negative
        (layout.comparisonLowerLayout wide) (by omega)).seq
        ((Circuit.unitary (operations := operations) (classicalOracles := services)
          (allowAllocation := false)
          (native (oracles := oracles) physical sameWires (flagGates layout))).seq
          (Circuit.unitary (operations := operations) (classicalOracles := services)
            (allowAllocation := false)
            (native (oracles := oracles) physical sameWires layout.activePairGates)))))

private lemma fixed_record (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (gates : List (GateSpec encoding)) :
    NativeRecord (oracles := oracles) (operations := operations) (services := services)
      physical sameWires (.unitary (native physical sameWires gates))
      (fun _ => gates) (fun _ => ()) := by
  intro environment reference history _ initial
  exact (Circuit.execute_unitary environment initial (native physical sameWires gates)).trans
    (ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _)

/-- Every full input block follows the original native comparison matrix and its real path. -/
lemma activeCode_record (layout : Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (negative : CInputRef ctx (.unsignedWord width)) :
    ∃ record, NativeRecord (oracles := oracles) (operations := operations) (services := services)
      physical sameWires (activeCode layout wide physical sameWires negative)
      (fun store => activeWord layout wide (storedWord negative store)) record := by
  obtain ⟨fullRecord, fullActual⟩ := Carry.clean_record (oracles := oracles)
    (operations := operations) (services := services) false physical sameWires negative
      (layout.comparisonLayout wide) le_rfl
  obtain ⟨lowerRecord, lowerActual⟩ := Carry.clean_record (oracles := oracles)
    (operations := operations) (services := services) true physical sameWires negative
      (layout.comparisonLowerLayout wide) (by omega)
  have restoreActual := fixed_record (oracles := oracles) (operations := operations)
    (services := services) physical sameWires layout.activePairGates
  have flagActual := fixed_record (oracles := oracles) (operations := operations)
    (services := services) physical sameWires (flagGates layout)
  have lastActual := nativeRecord_seq physical sameWires _ _ _ _ _ _ flagActual restoreActual
  have lowerTail := nativeRecord_seq physical sameWires _ _ _ _ _ _ lowerActual lastActual
  have fullTail := nativeRecord_seq physical sameWires _ _ _ _ _ _ fullActual lowerTail
  have complete := nativeRecord_seq physical sameWires _ _ _ _ _ _ restoreActual fullTail
  refine ⟨fun store => ((), fullRecord store, lowerRecord store, (), ()), ?_⟩
  dsimp only [Carry.orderedWord] at complete
  simpa only [Bool.false_eq_true, ite_false, ite_true, activeCode, activeWord,
    BitVec.setWidth_eq, List.append_assoc] using complete

/-- The literal five-factor syntax bound includes both native arms of every carry bit. -/
lemma activeCode_size (layout : Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (negative : CInputRef ctx (.unsignedWord width)) :
    (activeCode (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires negative).size ≤ 46 * width + 46 * (width - 1) + 21 := by
  have full := Carry.code_size (oracles := oracles) (operations := operations)
    (services := services) true false physical sameWires negative
      (layout.comparisonLayout wide) le_rfl
  have lower := Carry.code_size (oracles := oracles) (operations := operations)
    (services := services) true true physical sameWires negative
      (layout.comparisonLowerLayout wide) (by omega)
  have pairSize : (Circuit.unitary (operations := operations) (classicalOracles := services)
      (allowAllocation := false)
      (native (oracles := oracles) physical sameWires layout.activePairGates)).size = 5 := rfl
  have flagSize : (Circuit.unitary (operations := operations) (classicalOracles := services)
      (allowAllocation := false)
      (native (oracles := oracles) physical sameWires (flagGates layout))).size = 5 := rfl
  unfold activeCode
  change 1 + _ + (1 + _ + (1 + _ + (1 + _ + _))) ≤ _
  simp only [pairSize, flagSize]
  omega

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Comparison
