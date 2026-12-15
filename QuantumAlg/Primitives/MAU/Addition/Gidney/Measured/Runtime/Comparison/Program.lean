/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Comparison.Active
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Native.Record.Conditional

/-!
# Fixed comparison arms reading the actual zero-test result

The true zero result selects literal identity; the other fixed arm executes
exactly the original comparison body. The complete native record retains the
actual branch even for arbitrary source data. Correct threshold preparation
is a property of its real preceding classical instructions.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Comparison

noncomputable section

open Execution EncodedBit

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

/-- Read the actual stored zero-test bit and choose two completely fixed circuits. -/
def code (layout : Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (negative : CInputRef ctx (.unsignedWord width)) (isZero : CInputRef ctx .bit) :
    Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false :=
  .ifBit isZero
    (Circuit.id (model := .quantum AlgorithmGate.model oracles operations services)
      (allowAllocation := false) ctx)
    (activeCode (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires negative)

/-- The actually read zero flag determines the full native word, without discarding its record. -/
lemma code_record (layout : Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (negative : CInputRef ctx (.unsignedWord width)) (isZero : CInputRef ctx .bit) :
    ∃ record, NativeRecord (oracles := oracles) (operations := operations) (services := services)
      physical sameWires (code layout wide physical sameWires negative isZero)
      (fun store => if (store.read isZero).toBool then []
        else activeWord layout wide (storedWord negative store)) record := by
  obtain ⟨activeRecord, activeActual⟩ := activeCode_record (oracles := oracles)
    (operations := operations) (services := services) layout wide physical sameWires negative
  have chosen := nativeRecord_ifBit physical sameWires isZero _ _ _ _ _ _
    (nativeRecord_id (oracles := oracles) (operations := operations) (services := services)
      physical sameWires) activeActual
  exact ⟨_, chosen⟩

/-- Actual preparation readouts identify the selected word with the original threshold program. -/
lemma preparedWord_eq (layout : Reduction.Layout encoding width) (wide : 2 ≤ width)
    (negative : CInputRef ctx (.unsignedWord width)) (isZero : CInputRef ctx .bit)
    (store : Store ctx) (threshold : BitVec width)
    (negativeRead : storedWord negative store = -threshold)
    (zeroRead : (store.read isZero).toBool = decide (threshold = 0)) :
    (if (store.read isZero).toBool then [] else
      activeWord layout wide (storedWord negative store)) =
        layout.comparisonGates wide threshold := by
  rw [negativeRead, zeroRead]
  by_cases zero : threshold = 0
  · rw [decide_eq_true zero, ite_eq_left rfl,
      Reduction.Layout.comparisonGates, ite_eq_left zero]
  · rw [decide_eq_false zero, ite_eq_right (by decide : ¬ false = true)]
    exact activeWord_original layout wide threshold zero

/-- Both whole comparison arms contribute to the literal static syntax bound. -/
lemma code_size (layout : Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (negative : CInputRef ctx (.unsignedWord width)) (isZero : CInputRef ctx .bit) :
    (code (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires negative isZero).size ≤
        46 * width + 46 * (width - 1) + 23 := by
  have active := activeCode_size (oracles := oracles) (operations := operations)
    (services := services) layout wide physical sameWires negative
  unfold code
  change 1 + 1 + (activeCode (oracles := oracles) (operations := operations)
    (services := services) layout wide physical sameWires negative).size ≤ _
  omega

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Comparison
