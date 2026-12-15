/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Gap.ScheduleResources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Scalar
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Schedule.Order
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Prefix.Hadamard.Exact
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Prefix.InitialX.Bounds
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Prefix.InitialX.Resources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Record
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Inputs
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.InitialX.Values
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Gap.SelectorResources

/-! # Exact gate counts and parallel time on the actual bank record -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution ClassicalRoutines Gate.ClassicalMask

noncomputable section

private lemma sum_paid_below (width count : Nat) (within : count ≤ width) :
    (∑ index : Fin width, (decide (index.val < count)).toNat) = count := by
  induction width generalizing count with
  | zero =>
    have none : count = 0 := by omega
    subst count
    simp
  | succ width ih =>
    cases count with
    | zero => simp
    | succ count =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.zero_lt_succ, decide_true, Bool.toNat_true, Fin.val_succ,
        Nat.succ_lt_succ_iff]
      rw [ih count (Nat.le_of_succ_le_succ within)]
      omega

private lemma schedule_time_of_bit_bound {N width : Nat} (positive : 0 < N)
    (fits : N < 2 ^ (width + 1)) :
    let expansion := OrderExpansion.canonical N positive
    (∑ gap : Fin expansion.gaps, ((if gap.val = 0 then 1 else 5) +
      3 * gapWidth expansion gap)) ≤ 8 * width := by
  let expansion := OrderExpansion.canonical N positive
  have widths := orderPreparation_gapWidths_sum expansion
  have last : expansion.last < width + 1 := canonicalEll_below_capacity positive fits _
  have spanBound : expansion.last - expansion.first ≤ width := by omega
  have widthBound : (∑ gap : Fin expansion.gaps, gapWidth expansion gap) ≤ width :=
    widths.le.trans spanBound
  have gaps : expansion.gaps ≤ width :=
    (orderPreparation_gaps_le_span expansion).trans spanBound
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact (Nat.add_le_add ((depthControls_le expansion).trans (Nat.mul_le_mul_left 5 gaps))
    (Nat.mul_le_mul_left 3 widthBound)).trans_eq (by omega)

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    (bank : Bank ctx width)

private lemma suffixSteps_count_zero (event : Resource.Event (BankModel width oracles))
    (other : ∀ coordinate, event ≠ .classicalOperation coordinate)
    (count : Nat) (fits : count ≤ width)
    (path : (suffixSteps (model := BankModel width oracles) bank.suffix count fits false).Path) :
    ResourcePool.count event
      ((suffixSteps (model := BankModel width oracles) bank.suffix count fits false).resourcePool
        path) = 0 := by
  induction count with
  | zero => exact ResourcePool.count_zero event
  | succ count ih =>
    apply seq_count_zero false _ _ event (ih (by omega))
    exact bitWord_count false _ event other

private lemma suffixSteps_time_zero (count : Nat) (fits : count ≤ width)
    (path : (suffixSteps (model := BankModel width oracles) bank.suffix count fits false).Path) :
    (suffixSteps (model := BankModel width oracles) bank.suffix count fits false).quantumTime
      path = 0 := by
  induction count with
  | zero => rfl
  | succ count ih =>
    apply seq_quantumTime_zero false _ _ (ih (by omega))
    exact bitWord_quantumTime false _

private def bankClassicalCode : Circuit (BankModel width oracles) ctx ctx false :=
  (bank.constants (oracles := oracles)).seq
    (suffixScan (model := BankModel width oracles) (readWord bank.order) bank.suffix false)

private lemma bankClassical_count_zero (event : Resource.Event (BankModel width oracles))
    (other : ∀ coordinate, event ≠ .classicalOperation coordinate)
    (path : (bankClassicalCode (oracles := oracles) bank).Path) :
    ResourcePool.count event ((bankClassicalCode (oracles := oracles) bank).resourcePool path) =
      0 := by
  revert path
  unfold bankClassicalCode Bank.constants suffixScan ConstantWord.circuit
  repeat' first
    | exact constantFold_count false _ event other _
    | exact bitWord_count false _ event other
    | exact suffixSteps_count_zero bank event other width le_rfl
    | apply seq_count_zero

private lemma bankClassical_time_zero (path : (bankClassicalCode (oracles := oracles) bank).Path) :
    (bankClassicalCode (oracles := oracles) bank).quantumTime path = 0 := by
  revert path
  unfold bankClassicalCode Bank.constants suffixScan ConstantWord.circuit
  repeat' first
    | exact constantFold_quantumTime false _ _
    | exact bitWord_quantumTime false _
    | exact suffixSteps_time_zero bank width le_rfl
    | apply seq_quantumTime_zero

private def bankXCode : Circuit (BankModel width oracles) ctx ctx false :=
  Circuit.forRange (width + 1) (bank.initialXSlot (oracles := oracles))

private def bankHCode : Circuit (BankModel width oracles) ctx ctx false :=
  bank.lowHadamards.circuit (oracles := oracles) (width := width + 1)

/-- The paid X, parallel H and gap phases determine gate counts and time on the same path. -/
lemma Bank.native_resources (layout : bank.InputLayout) (prefixLayout : bank.PrefixLayout)
    {N : Nat} (positive : 0 < N) (fits : N < 2 ^ (width + 1))
    (store : Store ctx) (actual : (store.read (readWord bank.order)).toNat = N) :
    let path := (bank.record (oracles := oracles) store).2
    let source := OrderExpansion.canonical N positive
    ResourcePool.count (.gate (model := BankModel width oracles) .singleQubit)
      ((bank.circuit (oracles := oracles)).resourcePool path) = singleQubitCount source ∧
    ResourcePool.count (.gate (model := BankModel width oracles) .cnot)
      ((bank.circuit (oracles := oracles)).resourcePool path) = cnotCount source ∧
    (bank.circuit (oracles := oracles)).quantumTime path ≤ 10 * (width + 1) + 1 := by
  let m := BankModel width oracles
  let path := (bank.record (oracles := oracles) store).2
  let classicalPart := bankClassicalCode (oracles := oracles) bank
  let x := bankXCode (oracles := oracles) bank
  let h := bankHCode (oracles := oracles) bank
  let gaps := bankGapCode (oracles := oracles) bank
  let seeded := bank.seededStore (oracles := oracles) store
  let afterX := (bank.initialXRecord (oracles := oracles) seeded).1
  let xPath : x.Path := path.2.1
  let hPath : h.Path := path.2.2.1
  let gapPath : gaps.Path := path.2.2.2
  have values := bank.classical_slotValues (oracles := oracles) layout store actual
  have gapValues := bank.initialX_slotValues (oracles := oracles) prefixLayout seeded values
  have xCount := bank.initialX_singleQubit (oracles := oracles) prefixLayout seeded values
    positive fits
  have xCnot := bank.initialX_cnot (oracles := oracles) xPath
  have hCounts := bank.lowHadamards.gateCounts (oracles := oracles) (width := width + 1) hPath
  have gapCharges := paidGapSlots_native_resources (oracles := oracles) bank.scratch
    (readWord bank.order) (readWord bank.zero) (readWord bank.one) bank.suffix
    (readWord bank.oneBit) bank.position bank.qubit bank.openRotation false positive fits
    prefixLayout.operands afterX gapValues
  have timeSum : (bank.circuit (oracles := oracles)).quantumTime path =
      x.quantumTime xPath + (h.quantumTime hPath + gaps.quantumTime gapPath) := by
    let tail := h.seq gaps
    let next := x.seq tail
    have start := Circuit.quantumTime_seq classicalPart next path.1 path.2
    have middle : next.quantumTime path.2 = x.quantumTime xPath + tail.quantumTime path.2.2 :=
      Circuit.quantumTime_seq x tail xPath path.2.2
    have last : tail.quantumTime path.2.2 = h.quantumTime hPath + gaps.quantumTime gapPath :=
      Circuit.quantumTime_seq h gaps hPath gapPath
    have zero : classicalPart.quantumTime path.1 = 0 := bankClassical_time_zero bank path.1
    exact (start.trans (congrArg₂ Nat.add zero (middle.trans (congrArg (_ + ·) last)))).trans
      (Nat.zero_add _)
  have countSum (coordinate : AlgorithmGate.Coordinate) :
      ResourcePool.count (.gate (model := m) coordinate)
        ((bank.circuit (oracles := oracles)).resourcePool path) =
        ResourcePool.count (.gate (model := m) coordinate) (x.resourcePool xPath) +
          (ResourcePool.count (.gate (model := m) coordinate) (h.resourcePool hPath) +
            ResourcePool.count (.gate (model := m) coordinate) (gaps.resourcePool gapPath)) := by
    let event : Resource.Event m := .gate coordinate
    let tail := h.seq gaps
    let next := x.seq tail
    have first := Circuit.resourcePool_count_seq classicalPart next event path
    have middle := Circuit.resourcePool_count_seq x tail event path.2
    have last := Circuit.resourcePool_count_seq h gaps event path.2.2
    have off : ∀ operation, event ≠ .classicalOperation operation := by
      intro operation impossible
      change Resource.Event.gate (model := m) coordinate = _ at impossible
      cases impossible
    have zero : ResourcePool.count event (classicalPart.resourcePool path.1) = 0 :=
      bankClassical_count_zero bank event off path.1
    exact (first.trans (congrArg₂ Nat.add zero (middle.trans (congrArg (_ + ·) last)))).trans
      (Nat.zero_add _)
  let expansion := OrderExpansion.canonical N positive
  have fitsH : expansion.first ≤ width + 1 := by
    have below := canonicalEll_below_capacity positive fits ⟨0, expansion.count_pos⟩
    change expansion.first < width + 1 at below
    exact below.le
  have selected (index : Fin (width + 1)) :
      (afterX.read (.storage (workspaceBit bank.lowHadamards.cells index).toCStorageRef)).toBool =
        decide (index.val < expansion.first) := by
    rw [← bank.hadamardFlags index]
    have flag := bank.initialX_H_values (oracles := oracles) prefixLayout seeded values index
    change (afterX.read (readBit (bank.prefixFlags index).h)).toBool = _
    rw [flag]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact lowHadamardFlag_iff_original positive
  have hExact := PrefixHadamards.record_singleQubit (oracles := oracles) (width := width + 1)
    bank.lowHadamards afterX
  simp only [selected] at hExact
  rw [sum_paid_below _ _ fitsH] at hExact
  have hCount : ResourcePool.count (.gate (model := m) .singleQubit) (h.resourcePool hPath) =
      expansion.first := hExact
  change ResourcePool.count (.gate (model := m) .singleQubit) (x.resourcePool xPath) = _
    at xCount
  change ResourcePool.count (.gate (model := m) .cnot) (x.resourcePool xPath) = _ at xCnot
  have hCnot : ResourcePool.count (.gate (model := m) .cnot) (h.resourcePool hPath) = 0 :=
    hCounts.2
  obtain ⟨gapSingle, gapCnot, gapTime⟩ := gapCharges
  change ResourcePool.count (.gate (model := m) .singleQubit) (gaps.resourcePool gapPath) = _
    at gapSingle
  change ResourcePool.count (.gate (model := m) .cnot) (gaps.resourcePool gapPath) = _
    at gapCnot
  refine ⟨?_, ?_, ?_⟩
  · rw [countSum, xCount, hCount, gapSingle]
    exact (Nat.add_assoc _ _ _).symm
  · rw [countSum, xCnot, hCnot, gapCnot, Nat.zero_add, Nat.zero_add]
    rfl
  · have xTime := bank.initialX_time (oracles := oracles) xPath
    have hTime := bank.lowHadamards.quantumTime_le_one (oracles := oracles) (width := width + 1)
      hPath
    have gTime : gaps.quantumTime gapPath ≤ 8 * width :=
      gapTime.trans (schedule_time_of_bit_bound positive fits)
    exact timeSum.le.trans
      ((Nat.add_le_add xTime (Nat.add_le_add hTime gTime)).trans (by omega))

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
