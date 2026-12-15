/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Schedule
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Slot.Execution
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Classical

/-! # The actual slot list composes its complete Store-dependent operators in order -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

private abbrev ScheduleModel (width : Nat) (oracles : OracleModel) :=
  ExecutionModel.quantum (AlgorithmGate.Ratio.model 1 (width + 1)) oracles BitWord.model

section Fold

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    {allowAllocation : Bool}
    (atPair : SlotPair width → Circuit (ScheduleModel width oracles) ctx ctx allowAllocation)
    (record : (pair : SlotPair width) → Store ctx → Store ctx × (atPair pair).Path)
    (operator : SlotPair width → Store ctx → UnitaryOperator ctx.register)

/-- The actual tail receives the Store left by the preceding selected slot. -/
def slotFoldRecord :
    (pairs : List (SlotPair width)) → Store ctx → Store ctx × (slotFold atPair pairs).Path
  | [], store => (store, ())
  | pair :: tail, store =>
    Circuit.sequenceStoreRecord (atPair pair) (slotFold atPair tail)
      (record pair) (slotFoldRecord tail) store

/-- Compose in chronological order on each actual intermediate Store. -/
def slotFoldOperator : List (SlotPair width) → Store ctx → UnitaryOperator ctx.register
  | [], _ => 1
  | pair :: tail, store =>
    slotFoldOperator tail (record pair store).1 * operator pair store

/-- The next actual paid slot always receives the invariant on the preceding real Store. -/
lemma slotFold_preserves (invariant : Store ctx → Prop)
    (step : ∀ pair store, invariant store → invariant (record pair store).1)
    (pairs : List (SlotPair width)) (store : Store ctx) (initial : invariant store) :
    invariant (slotFoldRecord atPair record pairs store).1 := by
  induction pairs generalizing store with
  | nil => exact initial
  | cons pair tail preserved =>
    exact preserved (record pair store).1 (step pair store initial)

/-- Exact list induction on the actual unrolled code and all carried histories. -/
lemma slotFold_executeStoreUnitaryRecord
    (environment : (ScheduleModel width oracles).Environment)
    (slotActual : ∀ (pair : SlotPair width) (Reference : Register) {History : Type}
      [Fintype History]
      (state : State ctx Reference (ClassicalOracleModel.empty.HiddenState × History)),
      Circuit.ExecutesStoreUnitaryRecord (atPair pair) (record pair) (operator pair)
        environment Reference state) (pairs : List (SlotPair width)) :
    ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (ClassicalOracleModel.empty.HiddenState × History)),
      Circuit.ExecutesStoreUnitaryRecord (slotFold atPair pairs)
        (slotFoldRecord atPair record pairs) (slotFoldOperator atPair record operator pairs)
        environment Reference state := by
  induction pairs with
  | nil =>
    intro Reference History finite state
    exact Circuit.HasStoreUnitaryRecordOn.of_classical (fun _ => True)
      (Circuit.id (model := ScheduleModel width oracles) (allowAllocation := allowAllocation) ctx)
      (fun store => (store, ()))
      environment (by
        intro ref prior priorFinite input
        exact (Circuit.execute_id_mapClassical (allowAllocation := allowAllocation) environment
          ref input).trans
          (ExecutionState.executionState_mapClassical_congr _ rfl)) Reference state
      (fun _ _ => trivial)
  | cons pair tail tailActual =>
    intro Reference History finite state
    change Circuit.ExecutesStoreUnitaryRecord ((atPair pair).seq (slotFold atPair tail))
      (Circuit.sequenceStoreRecord (atPair pair) (slotFold atPair tail)
        (record pair) (slotFoldRecord atPair record tail))
      (fun store => slotFoldOperator atPair record operator tail (record pair store).1 *
        operator pair store) environment Reference state
    exact Circuit.execute_sequenceStoreUnitaryRecord (atPair pair) (slotFold atPair tail)
      (record pair) (slotFoldRecord atPair record tail)
      (operator pair) (slotFoldOperator atPair record operator tail)
      environment (slotActual pair) tailActual Reference state

end Fold

section PaidSchedule

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    (scratch : SlotScratch ctx width)
    (order zero one : CInputRef ctx (.unsignedWord (width + 1)))
    (suffix : Fin (width + 1) → CWriteRef ctx (.unsignedWord (width + 1)))
    (oneBit : CInputRef ctx (.unsignedWord 1))
    (position : Fin (width + 1) ↪ Fin ctx.systemCount)
    (qubit : ∀ index, (ctx.quantumLayout.wire (position index)).dimension = 2)
    (physical : ∀ pair : SlotPair width, OpenRotationPlacement
      (position pair.1) (position pair.2.val) oneBit (readWord (suffix pair.1)))

local notation "m" => ScheduleModel width oracles
local notation "scan" => fun permission => suffixScan (model := m) order suffix permission
local notation "scanRecord" => fun permission =>
  suffixScanRecordWith (model := m) suffix permission order

private def paidScheduleSlot (permission : Bool) (pair : SlotPair width) :
    Circuit m ctx ctx permission :=
  paidSlot (oracles := oracles) scratch order zero one suffix oneBit position qubit
    pair.1 pair.2.val pair.2.property (physical pair) permission

private def paidScheduleSlotRecord (permission : Bool) (pair : SlotPair width) (store : Store ctx) :
    Store ctx × (paidScheduleSlot (oracles := oracles) scratch order zero one suffix oneBit position
      qubit physical permission pair).Path :=
  paidSlotRecord (oracles := oracles) scratch order zero one suffix oneBit position qubit
    pair.1 pair.2.val pair.2.property (physical pair) store permission

local notation "slotCode" => paidScheduleSlot (oracles := oracles) scratch order zero one suffix
  oneBit position qubit physical
local notation "slotRecord" => paidScheduleSlotRecord (oracles := oracles) scratch order zero one
  suffix oneBit position qubit physical

/-- The bank uses this exact fold after its prior paid scan and prefix phases. -/
lemma paidGapSlots_executeStoreUnitaryRecord
    (environment : (ScheduleModel width oracles).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (ClassicalOracleModel.empty.HiddenState × History))
    (permission : Bool := true) :
    let nextOperator (pair : SlotPair width) :=
      paidSlotOperator scratch order zero one suffix oneBit position qubit pair.1
        pair.2.val pair.2.property (physical pair) environment.quantum
        (allowAllocation := permission)
    Circuit.ExecutesStoreUnitaryRecord
      (paidGapSlots scratch order zero one suffix oneBit position qubit physical permission)
      (slotFoldRecord (slotCode permission) (slotRecord permission) (slotPairs width))
      (slotFoldOperator (slotCode permission) (slotRecord permission)
        nextOperator (slotPairs width)) environment Reference state := by
  dsimp only
  exact slotFold_executeStoreUnitaryRecord (slotCode permission) (slotRecord permission) _
    environment (fun pair ref {_} _ current => paidSlot_executeStoreUnitaryRecord
      scratch order zero one suffix oneBit position qubit pair.1 pair.2.val pair.2.property
      (physical pair) environment ref current permission) (slotPairs width)
    Reference state

/-- The complete native path begins with the real scan and contains every fixed slot thereafter. -/
def paidGapScheduleRecord (store : Store ctx) (allowAllocation : Bool := true) :
    Store ctx × (paidGapSchedule (oracles := oracles) scratch order zero one suffix oneBit position
      qubit physical allowAllocation).Path :=
  Circuit.sequenceStoreRecord (scan allowAllocation)
    (slotFold (slotCode allowAllocation) (slotPairs width)) (scanRecord allowAllocation)
    (slotFoldRecord (slotCode allowAllocation) (slotRecord allowAllocation) (slotPairs width)) store

/-- Compute the consecutive quantum operators from the Store returned by the actual scan. -/
def paidGapScheduleOperator (environment : oracles.Interpretation) (store : Store ctx)
    (allowAllocation : Bool := true) :
    UnitaryOperator ctx.register :=
  let slotOperator (pair : SlotPair width) :=
    paidSlotOperator scratch order zero one suffix oneBit position qubit
      pair.1 pair.2.val pair.2.property (physical pair) environment
      (allowAllocation := allowAllocation)
  slotFoldOperator (slotCode allowAllocation) (slotRecord allowAllocation) slotOperator
    (slotPairs width) (scanRecord allowAllocation store).1

/-- The whole paid gap phase composes on the actual intermediate Store and preserves Reference. -/
lemma paidGapSchedule_executeStoreUnitaryRecord
    (environment : (ScheduleModel width oracles).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (ClassicalOracleModel.empty.HiddenState × History))
    (allowAllocation : Bool := true) :
    Circuit.ExecutesStoreUnitaryRecord
      (paidGapSchedule scratch order zero one suffix oneBit position qubit physical allowAllocation)
      (paidGapScheduleRecord scratch order zero one suffix oneBit position qubit physical
        (allowAllocation := allowAllocation))
      (paidGapScheduleOperator scratch order zero one suffix oneBit position qubit physical
        environment.quantum (allowAllocation := allowAllocation)) environment Reference state := by
  let slotOperator (pair : SlotPair width) :=
    paidSlotOperator scratch order zero one suffix oneBit position qubit
      pair.1 pair.2.val pair.2.property (physical pair) environment.quantum
      (allowAllocation := allowAllocation)
  have runScan := Circuit.HasStoreUnitaryRecordOn.of_classical (fun _ => True)
    (scan allowAllocation) (scanRecord allowAllocation) environment
    (suffixScan_executeWith suffix environment allowAllocation order)
  have actual := Circuit.execute_sequenceStoreUnitaryRecord (scan allowAllocation)
    (slotFold (slotCode allowAllocation) (slotPairs width)) (scanRecord allowAllocation)
    (slotFoldRecord (slotCode allowAllocation) (slotRecord allowAllocation) (slotPairs width))
    (fun _ => 1) (slotFoldOperator (slotCode allowAllocation) (slotRecord allowAllocation)
      slotOperator (slotPairs width)) environment
    (by
      intro ref prior finite input
      exact runScan ref input (fun _ _ => trivial))
    (slotFold_executeStoreUnitaryRecord (slotCode allowAllocation) (slotRecord allowAllocation)
      slotOperator environment
      (fun pair ref {_} _ current => paidSlot_executeStoreUnitaryRecord scratch order zero one
        suffix oneBit position qubit pair.1 pair.2.val pair.2.property (physical pair)
        environment ref current allowAllocation) (slotPairs width))
    Reference state
  unfold Circuit.ExecutesStoreUnitaryRecord paidGapScheduleRecord paidGapScheduleOperator
  simp only [mul_one] at actual
  refine actual.trans ?_
  exact @ExecutionState.executionState_mapClassical_congr _ _ _ _ _ _ _ _ _ _ rfl

end PaidSchedule

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
