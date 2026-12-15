/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.Resources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Gap.SlotResources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Prefix.Hadamard.Resources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Prefix.InitialX.Bounds
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Schedule
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Resources

/-! # Coherent preparation uses no quantum queries or Toffoli gates -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution Gate.ClassicalMask

noncomputable section

variable {oracles : OracleModel} {ctx : RuntimeCtx .quantum} {width : Nat}

private inductive QuietBankEvent (oracles : OracleModel) where
  | query (coordinate : oracles.Coordinate)
  | toffoli

private def QuietBankEvent.original {oracles : OracleModel} (operations : ClassicalOpModel) :
    QuietBankEvent oracles → Resource.Event (.quantum AlgorithmGate.model oracles operations)
  | .query coordinate => .oracle coordinate
  | .toffoli => .gate .toffoli

private def QuietBankEvent.inBank {oracles : OracleModel} (quiet : QuietBankEvent oracles)
    (width : Nat) : Resource.Event (BankModel width oracles) :=
  AlgorithmGate.Ratio.includeEvent (numeratorWidth := 1) (denominatorWidth := width + 1)
    (quiet.original BitWord.model)

private lemma QuietBankEvent.notClassical {oracles : OracleModel} (quiet : QuietBankEvent oracles)
    (width : Nat) (operand : (BankModel width oracles).ClassicalCoordinate) :
    quiet.inBank width ≠ .classicalOperation operand := by
  cases quiet <;> intro impossible <;> cases impossible

private lemma gapHadamards_quiet_zero (position : Fin (width + 1) ↪ Fin ctx.systemCount)
    (qubit : ∀ index, (ctx.quantumLayout.wire (position index)).dimension = 2)
    (lower upper : Fin (width + 1)) (ordered : lower < upper)
    (quiet : QuietBankEvent oracles) :
    ResourcePool.count (quiet.original ClassicalOpModel.empty)
      (gapHadamards (oracles := oracles) position qubit lower upper ordered).eventCost = 0 := by
  rw [gapHadamards, UnitaryCircuit.indexedProduct_eventCost, ResourcePool.count_add,
    ResourcePool.count_finset_sum]
  simp_rw [openHadamard, UnitaryCircuit.placeAt_eventCost,
    Gate.OpenControl.hadamard_eventCost, ResourcePool.count_add]
  cases quiet <;> simp [QuietBankEvent.original]

private lemma gapSlot_quiet_zero (scratch : SlotScratch ctx width)
    (order zero one : CInputRef ctx (.unsignedWord (width + 1)))
    (suffix : Fin (width + 1) → CWriteRef ctx (.unsignedWord (width + 1)))
    (oneBit : CInputRef ctx (.unsignedWord 1))
    (position : Fin (width + 1) ↪ Fin ctx.systemCount)
    (qubit : ∀ index, (ctx.quantumLayout.wire (position index)).dimension = 2)
    (pair : SlotPair width)
    (physical : OpenRotationPlacement (position pair.1) (position pair.2.val)
      oneBit (readWord (suffix pair.1))) (quiet : QuietBankEvent oracles)
    (path : (paidSlot (oracles := oracles) scratch order zero one suffix oneBit position qubit
      pair.1 pair.2.val pair.2.property physical false).Path) :
    ResourcePool.count (quiet.inBank width)
      ((paidSlot (oracles := oracles) scratch order zero one suffix oneBit position qubit
        pair.1 pair.2.val pair.2.property physical false).resourcePool path) = 0 := by
  let event : Resource.Event (BankModel width oracles) := quiet.inBank width
  let first := rotation (oracles := oracles) (operations := BitWord.model)
    (services := ClassicalOracleModel.empty) (allowAllocation := false)
    oneBit (readWord (suffix pair.1)) 0
    (position pair.2.val) (qubit pair.2.val)
  let later := placedOpenRotation (oracles := oracles) physical
  let hadamards := gapHadamards (oracles := oracles) position qubit pair.1 pair.2.val
    pair.2.property
  let armed := gapChoice (SlotScratch.gap scratch)
  let initial := firstChoice scratch
  let action := gapCode armed initial first later hadamards
  have ledger := selector_ledger scratch order zero one suffix oneBit pair false action path
  refine (ledger.1 event (quiet.notClassical width)).trans ?_
  have unchanged : ResourcePool.count (quiet.original BitWord.model)
      (hadamards.eventCost BitWord.model) = 0 := by
    rw [UnitaryCircuit.unitaryCircuit_event_count_classical_context]
    have plain := gapHadamards_quiet_zero position qubit pair.1 pair.2.val pair.2.property quiet
    cases quiet <;> exact plain
  have hCharge := (includedHadamards_count (width := width + 1) (operations := BitWord.model)
    hadamards (quiet.original BitWord.model)).trans unchanged
  -- The three branches are the actual idle, initial, and later path tags.
  change ResourcePool.count event ((gapCode armed initial first later hadamards).resourcePool
    path.2) = _
  cases split : path.2 with
  | inr skipped => exact ResourcePool.count_zero _
  | inl active =>
    rcases active with ⟨path, ⟨⟩⟩
    cases path with
    | inl initialPath =>
      have measured : ResourcePool.count event (first.resourcePool initialPath) = 0 := by
        change ResourcePool.count event (ResourcePool.ofList [.gate .singleQubit]) = _
        cases quiet <;> simp [event, QuietBankEvent.inBank,
          QuietBankEvent.original, AlgorithmGate.Ratio.includeEvent]
      exact (gapCode_first_count armed initial first later hadamards event initialPath).trans
        (congrArg₂ Nat.add measured hCharge)
    | inr laterPath =>
      have measured : ResourcePool.count event (later.resourcePool laterPath) = 0 := by
        unfold Circuit.resourcePool
        have trace := openRotation_eventTrace (oracles := oracles) (operations := BitWord.model)
          physical.separate physical.localOne physical.localDenominator
          physical.controlWire physical.targetWire physical.controlQubit physical.targetQubit
          laterPath
        exact (congrArg (fun trace => ResourcePool.count event (ResourcePool.ofList trace))
          trace).trans (by cases quiet <;> simp [event, QuietBankEvent.inBank,
            QuietBankEvent.original, AlgorithmGate.Ratio.includeEvent])
      exact (gapCode_later_count armed initial first later hadamards event laterPath).trans
        (congrArg₂ Nat.add measured hCharge)

variable (bank : Bank ctx width) (quiet : QuietBankEvent oracles)

private lemma Bank.gap_quiet_zero (path : (bankGapCode (oracles := oracles) bank).Path) :
    ResourcePool.count (quiet.inBank width)
      ((bankGapCode (oracles := oracles) bank).resourcePool path) = 0 := by
  let event : Resource.Event (BankModel width oracles) := quiet.inBank width
  let atPair (pair : SlotPair width) :=
    paidSlot (oracles := oracles) bank.scratch (readWord bank.order) (readWord bank.zero)
      (readWord bank.one) bank.suffix (readWord bank.oneBit) bank.position bank.qubit
      pair.1 pair.2.val pair.2.property (bank.openRotation pair) false
  have each (pair : SlotPair width) (path : (atPair pair).Path) :
      ResourcePool.count event ((atPair pair).resourcePool path) = 0 :=
    gapSlot_quiet_zero bank.scratch (readWord bank.order) (readWord bank.zero) (readWord bank.one)
      bank.suffix (readWord bank.oneBit) bank.position bank.qubit pair (bank.openRotation pair)
      quiet path
  have zero (slots : List (SlotPair width)) (record : (slotFold atPair slots).Path) :
      ResourcePool.count event ((slotFold atPair slots).resourcePool record) = 0 := by
    induction slots with
    | nil => exact ResourcePool.count_zero _
    | cons pair other ih =>
      exact (Circuit.resourcePool_count_seq (atPair pair) (slotFold atPair other)
        event record).trans (congrArg₂ Nat.add (each pair record.1) (ih record.2))
  exact zero (slotPairs width) path

private lemma Bank.x_quiet_zero (path : (bankXCode (oracles := oracles) bank).Path) :
    ResourcePool.count (quiet.inBank width)
      ((bankXCode (oracles := oracles) bank).resourcePool path) = 0 := by
  let event : Resource.Event (BankModel width oracles) := quiet.inBank width
  have bound := Circuit.forRange_event_count event (width + 1)
    (bank.initialXSlot (oracles := oracles)) 0 (by
      intro index selected
      let flags := bank.prefixFlags index
      let flag := readBit flags.x
      let native := prefixGate (oracles := oracles) (width := width + 1) flag
        (bank.position index) (bank.qubit index) Gate.XOp
      let selector := bankPrefixSelector (oracles := oracles) bank index
      let placed := Circuit.embed (allowAllocation := false) (ContextEmbedding.identity ctx)
        native
      have loadZero := prefixSelector_count (model := BankModel width oracles) bank.scratch
        (readWord bank.order) (readWord bank.zero) (bank.suffix index) (readWord bank.oneBit)
        index flags false event (quiet.notClassical width) selected.1
      have branchZero (arm : native.Path) : ResourcePool.count event
          (native.resourcePool arm) = 0 := by
        change Unit ⊕ Unit at arm
        cases arm with
        | inl ran =>
          cases ran
          change ResourcePool.count event (ResourcePool.ofList [.gate .singleQubit]) = 0
          cases quiet <;> simp [event, QuietBankEvent.inBank,
            QuietBankEvent.original, AlgorithmGate.Ratio.includeEvent]
        | inr idle =>
          cases idle
          exact ResourcePool.count_zero event
      have gateZero : ResourcePool.count event (placed.resourcePool selected.2) = 0 := by
        change ResourcePool.count event (native.resourcePool selected.2) = _
        exact branchZero selected.2
      exact (Circuit.resourcePool_count_seq selector placed event selected).trans
        ((congrArg₂ Nat.add loadZero gateZero).trans (Nat.zero_add 0))) path
  exact bound.trans (Nat.mul_zero _)

private lemma Bank.h_quiet_zero (path : (bankHCode (oracles := oracles) bank).Path) :
    ResourcePool.count (quiet.inBank width)
      ((bankHCode (oracles := oracles) bank).resourcePool path) = 0 := by
  let layer := bank.lowHadamards
  let tree := allocatedTree layer.target layer.cells layer.distinct
  obtain ⟨uses, _, trace⟩ := prefixH_tree_trace (oracles := oracles) (width := width + 1) tree path
  unfold Circuit.resourcePool
  change ResourcePool.count (quiet.inBank width)
    (ResourcePool.ofList ((layerCode (oracles := oracles) (width := width + 1) tree).eventTrace
      path)) = 0
  rw [trace]
  cases quiet <;> simp [ResourcePool.count_ofList, List.count_replicate, prefixHEvent,
    QuietBankEvent.inBank, QuietBankEvent.original, AlgorithmGate.Ratio.includeEvent]

/-- No prepared path spends either absent gate coordinate. -/
private lemma Bank.quiet_zero (path : (bank.circuit (oracles := oracles)).Path) :
    ResourcePool.count (quiet.inBank width)
      ((bank.circuit (oracles := oracles)).resourcePool path) = 0 := by
  let event : Resource.Event (BankModel width oracles) := quiet.inBank width
  let seed := bankClassicalCode (oracles := oracles) bank
  let x := bankXCode (oracles := oracles) bank
  let h := bankHCode (oracles := oracles) bank
  let gaps := bankGapCode (oracles := oracles) bank
  let tail := h.seq gaps
  let after := x.seq tail
  let left : seed.Path := path.1
  let right : after.Path := path.2
  have initial := Circuit.resourcePool_count_seq seed after event (left, right)
  have middle := Circuit.resourcePool_count_seq x tail event right
  have final := Circuit.resourcePool_count_seq h gaps event right.2
  have leftZero := bankClassical_count_zero bank event (quiet.notClassical width) left
  have xZero := bank.x_quiet_zero quiet right.1
  have hZero := bank.h_quiet_zero quiet right.2.1
  have gapZero := bank.gap_quiet_zero quiet right.2.2
  have endZero := final.trans (congrArg₂ Nat.add hZero gapZero)
  have middleZero := middle.trans (congrArg₂ Nat.add xZero endZero)
  exact initial.trans (congrArg₂ Nat.add leftZero middleZero)

/-- The placed paid preparation issues no quantum query. -/
lemma Bank.query_zero (coordinate : oracles.Coordinate)
    (path : (bank.circuit (oracles := oracles)).Path) :
    ResourcePool.count (model := BankModel width oracles) (.oracle coordinate)
      ((bank.circuit (oracles := oracles)).resourcePool path) = 0 :=
  bank.quiet_zero (.query coordinate) path

/-- The placed paid preparation contains no Toffoli gate. -/
lemma Bank.toffoli_zero (path : (bank.circuit (oracles := oracles)).Path) :
    ResourcePool.count (model := BankModel width oracles) (.gate .toffoli)
      ((bank.circuit (oracles := oracles)).resourcePool path) = 0 :=
  bank.quiet_zero .toffoli path

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
