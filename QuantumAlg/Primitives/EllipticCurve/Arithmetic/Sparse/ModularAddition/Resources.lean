/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Sparse.Resources
import all QuantumAlg.Primitives.MAU.Addition.TTK.Resources
import all QuantumAlg.Primitives.MAU.Addition.HRS.Carry.Resources
import all QuantumAlg.Components.Encoded.BitGates.QuantumTime
import all QuantumAlg.Components.Encoded.BitGates.Resources

/-!
# Exact parameterized native modular-addition counts
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition

noncomputable section

open QuantumAlg QuantumAlg.EncodedBit GateSpec

private lemma genericCarry_toffoli (w : Nat) (constant : Fin (2 ^ w))
    (hw : 3 ≤ w) (odd : constant.val.testBit 0 = true) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (MAU.Addition.HRS.carryProgram w constant).eventCost = 4 * w - 8 := by
  cases w with
  | zero => omega
  | succ w =>
    cases w with
    | zero => omega
    | succ w =>
      cases w with
      | zero => omega
      | succ w =>
        rw [MAU.Addition.HRS.hrsCarry_toffoli_count]
        simp only [odd, Bool.toNat_true, Nat.succ_ne_zero, ite_false]
        omega

private lemma sparse_events (params : Parameters)
    (focus : Resource.Event (.quantum AlgorithmGate.model .empty)) :
    ResourcePool.count focus (sparseComplementProgram params).eventCost =
      ResourcePool.count focus (suffixIncrementProgram params (width params) le_rfl).eventCost +
        termsCount params focus := by
  simp only [sparseComplementProgram, suffixIncrementProgram, programList_eventCost,
    ResourcePool.count_ofList, sparseComplementGates, List.map_append, List.count_append,
    signedSuffix_count]

private lemma add_events (params : Parameters)
    (focus : Resource.Event (.quantum AlgorithmGate.model .empty)) :
    ResourcePool.count focus (additionProgram params).eventCost =
      ResourcePool.count focus (MAU.Addition.TTK.overflowProgram (width params)).eventCost +
        ResourcePool.count focus (complementCarryProgram params).eventCost +
          ResourcePool.count focus (sparseComplementProgram params).eventCost +
            ResourcePool.count focus (MAU.Addition.TTK.comparisonProgram (width params)).eventCost
              := by
  simp only [additionProgram, additionGates, MAU.Addition.TTK.overflowProgram,
    complementCarryProgram, sparseComplementProgram, MAU.Addition.TTK.comparisonProgram,
    programList_eventCost, ResourcePool.count_ofList, List.map_append, List.count_append]

lemma symbolic_toffoli (params : Parameters) (hw : 3 ≤ width params)
    (odd : (complement params).testBit 0 = true) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (additionProgram params).eventCost = 36 * width params - 40 + termsToffolis params := by
  rw [add_events, MAU.Addition.TTK.ttkOverflow_toffoli_count,
    complementCarry_eventCost, genericCarry_toffoli (width params) (complementWord params) hw odd,
    sparse_events, suffixIncrement_toffoli_count params _ _ (by omega), termsCount_toffoli,
    MAU.Addition.TTK.ttkComparison_toffoli_count]
  have hn : width params ≠ 0 := by omega
  simp only [hn, ite_false]
  omega

/-- Both actually traversed high-bit prefixes of the complement carry. -/
def carryHighCount (params : Parameters) : Nat :=
  MAU.Addition.HRS.highConstantCount (complement params) (width params - 1) +
    MAU.Addition.HRS.highConstantCount (complement params) (width params - 2)

private lemma genericCarry_cnot (w : Nat) (constant : Fin (2 ^ w)) (hw : 2 ≤ w) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (MAU.Addition.HRS.carryProgram w constant).eventCost =
      MAU.Addition.HRS.highConstantCount constant.val (w - 1) +
        MAU.Addition.HRS.highConstantCount constant.val (w - 2) := by
  cases w with
  | zero => omega
  | succ w =>
      cases w with
      | zero => omega
      | succ w => simpa using MAU.Addition.HRS.hrsCarry_cnot_count w constant

private lemma genericCarry_x (w : Nat) (constant : Fin (2 ^ w)) (hw : 2 ≤ w) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (MAU.Addition.HRS.carryProgram w constant).eventCost =
      2 * (MAU.Addition.HRS.highConstantCount constant.val (w - 1) +
        MAU.Addition.HRS.highConstantCount constant.val (w - 2)) := by
  cases w with
  | zero => omega
  | succ w =>
      cases w with
      | zero => omega
      | succ w => simpa using MAU.Addition.HRS.hrsCarry_x_count w constant

/-- Relocation preserves every CNOT in both actual carry traversals. -/
lemma complementCarry_cnot_count (params : Parameters) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (complementCarryProgram params).eventCost = carryHighCount params := by
  rw [complementCarry_eventCost]
  exact genericCarry_cnot (width params) (complementWord params) (atLeastTwo params)

/-- Every selected high constant bit contributes its actual pair of X gates. -/
lemma complementCarry_x_count (params : Parameters) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (complementCarryProgram params).eventCost = 2 * carryHighCount params := by
  rw [complementCarry_eventCost]
  exact genericCarry_x (width params) (complementWord params) (atLeastTwo params)

/-- Exact CNOT count from the sum, both carry prefixes, signed suffixes and cleanup. -/
lemma symbolic_cnot (params : Parameters) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (additionProgram params).eventCost =
      17 * width params - 16 + termsCNOTs params + carryHighCount params := by
  rw [add_events, MAU.Addition.TTK.ttkOverflow_cnot_count, complementCarry_cnot_count,
    sparse_events, suffixIncrement_cnot_count, termsCount_cnot,
    MAU.Addition.TTK.ttkComparison_cnot_count]
  have hw := atLeastTwo params
  simp only [ite_eq_left hw]
  omega

/-- Only the constant carry emits uncontrolled X gates. -/
lemma symbolic_x (params : Parameters) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (additionProgram params).eventCost = 2 * carryHighCount params := by
  have overflow : ResourcePool.count
      (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (MAU.Addition.TTK.overflowProgram (width params)).eventCost = 0 := by
    simpa using MAU.Addition.TTK.ttkOverflow_native_count (width params) (.gate .singleQubit)
  have low : ResourcePool.count
      (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (MAU.Addition.TTK.lowRippleProgram (width params)).eventCost = 0 := by
    simpa using MAU.Addition.TTK.ttkLowRipple_native_count (width params) (.gate .singleQubit)
  have sparse : ResourcePool.count
      (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (sparseComplementProgram params).eventCost = 0 := by
    rw [sparse_events, termsCount_x]
    simp only [suffixIncrement_eventCost,
      MAU.Addition.HRS.hrsControlledBorrowedIncrement_x_count, Nat.add_zero]
  rw [add_events, MAU.Addition.TTK.ttkComparison_native_count, overflow,
    complementCarry_x_count, sparse, low, Nat.zero_add, Nat.add_zero]

/-- No coordinate outside the native X/CNOT/Toffoli alphabet is emitted. -/
lemma addition_count_zero_of_outside (params : Parameters)
    (focus : Resource.Event (.quantum AlgorithmGate.model .empty))
    (outside : focus ∉ primitiveAlphabet) :
    ResourcePool.count focus (additionProgram params).eventCost = 0 :=
  programList_count_zero_of_not_mem_primitiveAlphabet
    (QubitLayout.canonical (encoding params).width) (additionGates params) focus outside

/-- The actual serial event count, including every uncomputed native instruction. -/
lemma symbolic_event_card (params : Parameters) (hw : 3 ≤ width params)
    (odd : (complement params).testBit 0 = true) :
    (additionProgram params).eventCost.card =
      (36 * width params - 40 + termsToffolis params) +
        (17 * width params - 16 + termsCNOTs params +
          carryHighCount params) + 2 * carryHighCount params := by
  have ledger : (additionProgram params).eventCost.card =
      primitiveEventCount (additionProgram params) := by
    rw [additionProgram, programList_eventCost_card, primitiveEventCount_programList]
  rw [ledger, primitiveEventCount, symbolic_x, symbolic_cnot,
    symbolic_toffoli params hw odd]
  omega

/-- Real quantum duration follows the stored serial schedule, not just its flattened gate count. -/
lemma symbolic_quantumTime (params : Parameters) (hw : 3 ≤ width params)
    (odd : (complement params).testBit 0 = true) :
    (additionProgram params).evaluatedEventDepth Resource.Event.quantumDuration =
      (36 * width params - 40 + termsToffolis params) +
        (17 * width params - 16 + termsCNOTs params +
          carryHighCount params) + 2 * carryHighCount params := by
  have duration : (additionProgram params).evaluatedEventDepth Resource.Event.quantumDuration =
      (additionProgram params).eventCost.card := by
    rw [additionProgram, programList_quantumTime, programList_eventCost_card]
  exact duration.trans (symbolic_event_card params hw odd)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition
