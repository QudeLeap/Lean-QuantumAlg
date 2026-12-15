/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Gap.ActionResources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Gap.SelectorResources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Gap.RotationResources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Slot.Exact
import all QuantumAlg.Core.Execution.Quantum.Gate.Instruction
import all QuantumAlg.Core.Execution.Circuit.OwnedLayoutView

/-! # Resource readback on the real paid slot's full chronological path -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

private abbrev Model (width : Nat) (oracles : OracleModel) :=
  ExecutionModel.quantum (AlgorithmGate.Ratio.model 1 (width + 1)) oracles BitWord.model

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    (scratch : SlotScratch ctx width)
    (order zero one : CInputRef ctx (.unsignedWord (width + 1)))
    (suffix : Fin (width + 1) → CWriteRef ctx (.unsignedWord (width + 1)))
    (oneBit : CInputRef ctx (.unsignedWord 1))
    (position : Fin (width + 1) ↪ Fin ctx.systemCount)
    (qubit : ∀ index, (ctx.quantumLayout.wire (position index)).dimension = 2)
    (pair : SlotPair width)
    (physical : OpenRotationPlacement (position pair.1) (position pair.2.val)
      oneBit (readWord (suffix pair.1)))
    (permission : Bool)

private def physicalSlotRecord (input : Store ctx) :
    Store ctx × (paidSlot (oracles := oracles) scratch order zero one suffix oneBit
      position qubit pair.1 pair.2.val pair.2.property physical permission).Path :=
  paidSlotRecord (oracles := oracles) scratch order zero one suffix oneBit position qubit
    pair.1 pair.2.val pair.2.property physical input permission

/-- A paid classical selector contributes neither nonclassical events nor quantum time,
regardless of which subsequent action was selected. -/
private lemma selector_ledger (action : Circuit (Model width oracles) ctx ctx false)
    (path : ((slotSelector (model := Model width oracles) scratch order zero one suffix oneBit
      pair.1 pair.2.val pair.2.property permission).seq
        (Circuit.embed (ContextEmbedding.identity ctx) action)).Path) :
    let code := (slotSelector (model := Model width oracles) scratch order zero one suffix
      oneBit pair.1 pair.2.val pair.2.property permission).seq
        (Circuit.embed (ContextEmbedding.identity ctx) action)
    (∀ event : Resource.Event (Model width oracles),
      (∀ coord, event ≠ .classicalOperation coord) →
      ResourcePool.count event (code.resourcePool path) =
        ResourcePool.count event (action.resourcePool path.2)) ∧
      code.quantumTime path = action.quantumTime path.2 := by
  let selector := slotSelector (model := Model width oracles) scratch order zero one suffix
    oneBit pair.1 pair.2.val pair.2.property permission
  let embedded := Circuit.embed (allowAllocation := permission) (ContextEmbedding.identity ctx)
    action
  constructor
  · intro event other
    have counted := Circuit.resourcePool_count_seq selector embedded event path
    have free := slotSelector_count scratch order zero one suffix oneBit pair.1 pair.2.val
      pair.2.property permission event other path.1
    rw [free, Nat.zero_add] at counted
    exact counted
  · have timed := Circuit.quantumTime_seq selector embedded path.1 path.2
    have free := slotSelector_quantumTime (model := Model width oracles) scratch order zero one
      suffix oneBit pair.1 pair.2.val pair.2.property permission path.1
    rw [free, Nat.zero_add] at timed
    exact timed.trans (Circuit.quantumTime_embed (allowAllocation := permission)
      (ContextEmbedding.identity ctx) action path.2)

variable (store : Store ctx)

/-- A selector's actual Store determines both the idle and active resource ledgers.
Inactive slots emit no gates or time. Active slots pay the chosen rotation and open H word. -/
lemma paidSlot_resources :
    let selected := (slotSelectorRecord (model := Model width oracles) scratch order zero one
      suffix oneBit pair.1 pair.2.val pair.2.property store permission).1
    let code := paidSlot (oracles := oracles) scratch order zero one suffix oneBit position
      qubit pair.1 pair.2.val pair.2.property physical permission
    let path := (physicalSlotRecord (oracles := oracles) scratch order zero one suffix oneBit
      position qubit pair physical permission store).2
    ((selected.read (gapChoice scratch.gap)).toBool = false →
      (∀ coordinate : AlgorithmGate.Coordinate,
        ResourcePool.count (.gate (model := Model width oracles) coordinate)
          (code.resourcePool path) = 0) ∧ code.quantumTime path = 0) ∧
    ((selected.read (gapChoice scratch.gap)).toBool = true →
      let isFirst := (selected.read (firstChoice scratch)).toBool
      let span := pair.2.val.val - pair.1.val
      ResourcePool.count (.gate (model := Model width oracles) .singleQubit)
        (code.resourcePool path) = (if isFirst then 1 else 4) + 4 * span ∧
      ResourcePool.count (.gate (model := Model width oracles) .cnot)
        (code.resourcePool path) = (if isFirst then 0 else 2) + span ∧
      code.quantumTime path ≤ (if isFirst then 1 else 5) + 3 * span) := by
  intro selected code path
  let lower := pair.1
  let upper := pair.2.val
  let ordered := pair.2.property
  let active := gapChoice scratch.gap
  let first := firstChoice scratch
  let rotate := rotation (oracles := oracles) (operations := BitWord.model)
    (services := ClassicalOracleModel.empty) (allowAllocation := false)
    oneBit (readWord (suffix lower)) 0 (position upper) (qubit upper)
  let opened := placedOpenRotation (oracles := oracles) physical
  let hadamards := gapHadamards (oracles := oracles) position qubit lower upper ordered
  let action := gapCode active first rotate opened hadamards
  let fullRecord := fun input : Store ctx => (input, GateModel.Operands.readWords
    (rotationApplication oneBit (readWord (suffix lower)) 0 (position upper) (qubit upper)) input)
  let openRecord := placedOpenRotationRecord (oracles := oracles) physical
  let branch := (gapCodeRecord active first rotate opened hadamards fullRecord openRecord
    selected).2
  have ledger := selector_ledger scratch order zero one suffix oneBit pair permission action path
  have gates (coordinate : AlgorithmGate.Coordinate) :
      ResourcePool.count (.gate (model := Model width oracles) coordinate)
        (code.resourcePool path) =
        ResourcePool.count (.gate (model := Model width oracles) coordinate)
          (action.resourcePool branch) :=
    ledger.1 (.gate coordinate) (by intro coord impossible; cases impossible)
  have timing : code.quantumTime path = action.quantumTime branch := ledger.2
  constructor
  · intro off
    have skipped := gapCodeRecord_idle_path active first rotate opened hadamards fullRecord
      openRecord selected off
    constructor
    · intro coordinate
      exact ((gates coordinate).trans (congrArg (fun child : action.Path =>
        ResourcePool.count (.gate (model := Model width oracles) coordinate)
          (action.resourcePool child)) skipped)).trans
          (ResourcePool.count_zero _)
    · exact timing.trans (congrArg (fun child : action.Path => action.quantumTime child) skipped)
  · intro enabled
    have singleH := includedHadamards_count (width := width + 1) (operations := BitWord.model)
      hadamards (.gate .singleQubit)
    rw [UnitaryCircuit.unitaryCircuit_event_count_classical_context] at singleH
    have singleH' := singleH.trans (gapHadamards_single_count (oracles := oracles)
      position qubit lower upper ordered)
    have cnotH := includedHadamards_count (width := width + 1) (operations := BitWord.model)
      hadamards (.gate .cnot)
    rw [UnitaryCircuit.unitaryCircuit_event_count_classical_context] at cnotH
    have cnotH' := cnotH.trans (gapHadamards_cnot_count (oracles := oracles)
      position qubit lower upper ordered)
    have hTime := (includedHadamards_quantumTime (width := width + 1)
      (operations := BitWord.model) hadamards).trans_eq
        (gapHadamards_unit_depth (oracles := oracles) position qubit lower upper ordered)
    dsimp only
    rw [gates .singleQubit, gates .cnot, timing]
    change ResourcePool.count (.gate (model := Model width oracles) .singleQubit)
        (action.resourcePool branch) =
        (if (selected.read first).toBool then 1 else 4) + 4 * (upper.val - lower.val) ∧
      ResourcePool.count (.gate (model := Model width oracles) .cnot)
        (action.resourcePool branch) =
        (if (selected.read first).toBool then 0 else 2) + (upper.val - lower.val) ∧
      action.quantumTime branch ≤ (if (selected.read first).toBool then 1 else 5) +
        3 * (upper.val - lower.val)
    unfold branch
    cases flag : (selected.read first).toBool
    · have later := gapCodeRecord_later_path active first rotate opened hadamards fullRecord
        openRecord selected enabled flag
      rw [later, gapCode_later_count, gapCode_later_count, gapCode_later_quantumTime]
      obtain ⟨singles, cnots, time⟩ := placedOpenRotation_ledger (oracles := oracles)
        oneBit (readWord (suffix lower)) physical (openRecord selected).2
      rw [singles, cnots, time]
      exact ⟨congrArg (4 + ·) singleH', congrArg (2 + ·) cnotH', Nat.add_le_add_left hTime 5⟩
    · have initial := gapCodeRecord_first_path active first rotate opened hadamards fullRecord
        openRecord selected enabled flag
      rw [initial, gapCode_first_count, gapCode_first_count, gapCode_first_quantumTime]
      obtain ⟨singles, cnots, time⟩ := fullRotation_ledger (oracles := oracles) (qubit upper)
        oneBit (readWord (suffix lower)) (fullRecord selected).2
      rw [singles, cnots, time]
      exact ⟨congrArg (1 + ·) singleH', congrArg (0 + ·) cnotH', Nat.add_le_add_left hTime 1⟩

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
