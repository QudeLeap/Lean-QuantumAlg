/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Constants
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Execution
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.InitialX
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Schedule.Execution
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Prefix.Hadamard.Record
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Classical

/-! # Complete actual execution with paired banks and the resident caller frame -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

section SingleBank

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel} (bank : Bank ctx width)

private def bankGapCode :
    Circuit (BankModel width oracles) ctx ctx false :=
  paidGapSlots (oracles := oracles) bank.scratch (readWord bank.order) (readWord bank.zero)
    (readWord bank.one) bank.suffix (readWord bank.oneBit) bank.position bank.qubit
    bank.openRotation false

private def bankGapSlot (pair : SlotPair width) :
    Circuit (BankModel width oracles) ctx ctx false :=
  paidScheduleSlot (oracles := oracles) bank.scratch (readWord bank.order) (readWord bank.zero)
    (readWord bank.one) bank.suffix (readWord bank.oneBit) bank.position bank.qubit
    bank.openRotation false pair

private def bankGapSlotRecord (pair : SlotPair width) (store : Store ctx) :
    Store ctx × (bankGapSlot (oracles := oracles) bank pair).Path :=
  paidScheduleSlotRecord (oracles := oracles) bank.scratch (readWord bank.order)
    (readWord bank.zero) (readWord bank.one) bank.suffix (readWord bank.oneBit)
    bank.position bank.qubit bank.openRotation false pair store

private abbrev Bank.seedCode (services : OracleModel) :
    Circuit (BankModel width services) ctx ctx false :=
  bank.constants.seq (suffixScan (readWord bank.order) bank.suffix false)

private abbrev Bank.seedRecord (services : OracleModel) (store : Store ctx) :
    Store ctx × (bank.seedCode services).Path :=
  Circuit.sequenceStoreRecord (bank.constants (oracles := services))
    (suffixScan (model := BankModel width services) (readWord bank.order) bank.suffix false)
    bank.constantsRecord
    (suffixScanRecordWith (model := BankModel width services) bank.suffix false
      (readWord bank.order)) store

private abbrev Bank.hGapCode (services : OracleModel) :
    Circuit (BankModel width services) ctx ctx false :=
  bank.lowHadamards.circuit.seq (bankGapCode bank)

private abbrev Bank.hGapRecord (services : OracleModel) (store : Store ctx) :
    Store ctx × (bank.hGapCode services).Path :=
  Circuit.sequenceStoreRecord
    (bank.lowHadamards.circuit (oracles := services) (width := width + 1)) (bankGapCode bank)
    (bank.lowHadamards.record (oracles := services) (width := width + 1))
    (slotFoldRecord (bankGapSlot bank) (bankGapSlotRecord bank) (slotPairs width)) store

private abbrev Bank.nativeCode (services : OracleModel) :
    Circuit (BankModel width services) ctx ctx false :=
  (Circuit.forRange (width + 1) bank.initialXSlot).seq (bank.hGapCode services)

private abbrev Bank.nativeRecord (services : OracleModel) (store : Store ctx) :
    Store ctx × (bank.nativeCode services).Path :=
  Circuit.sequenceStoreRecord (Circuit.forRange (width + 1) bank.initialXSlot)
    (bank.hGapCode services) bank.initialXRecord (bank.hGapRecord services) store

private def gapOperator (environment : oracles.Interpretation) :
    Store ctx → UnitaryOperator ctx.register :=
  slotFoldOperator (bankGapSlot (oracles := oracles) bank)
    (bankGapSlotRecord (oracles := oracles) bank)
    (fun pair store => paidSlotOperator bank.scratch (readWord bank.order) (readWord bank.zero)
      (readWord bank.one) bank.suffix (readWord bank.oneBit) bank.position bank.qubit pair.1
      pair.2.val pair.2.property (bank.openRotation pair) environment store false)
    (slotPairs width)

private def hGapOperator (environment : oracles.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  gapOperator bank environment
    (bank.lowHadamards.record (oracles := oracles) (width := width + 1) store).1 *
    bank.lowHadamards.operator environment store

private def nativeOperator (environment : oracles.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  hGapOperator bank environment (bank.initialXRecord (oracles := oracles) store).1 *
    bank.initialXOperator environment store

/-- The entire bank retains every concrete classical and native path from the original code. -/
def Bank.record (store : Store ctx) :
    Store ctx × (bank.circuit (oracles := oracles)).Path :=
  Circuit.sequenceStoreRecord (bank.seedCode oracles) (bank.nativeCode oracles)
    (bank.seedRecord oracles) (bank.nativeRecord oracles) store

/-- Read each operator on the exact post-Store of its predecessor in the real bank body. -/
def Bank.operator (environment : oracles.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  nativeOperator bank environment (bank.seedRecord oracles store).1

private lemma classical_execute (environment : (BankModel width oracles).Environment)
    (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (ClassicalOracleModel.empty.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (bank.seedCode oracles) (bank.seedRecord oracles)
      (fun _ => 1) environment Reference state := by
  refine Circuit.HasStoreUnitaryRecordOn.of_classical (fun _ => True) (bank.seedCode oracles)
    (bank.seedRecord oracles) environment ?_ Reference state (fun _ _ => trivial)
  intro ref prior finite input
  exact Circuit.execute_sequenceStoreRecord bank.constants
    (suffixScan (model := BankModel width oracles) (readWord bank.order) bank.suffix false)
    environment bank.constantsRecord
    (suffixScanRecordWith (model := BankModel width oracles) bank.suffix false
      (readWord bank.order))
    (bank.constants_execute environment)
    (suffixScan_executeWith bank.suffix environment false (readWord bank.order)) ref input

private lemma hGap_execute (environment : (BankModel width oracles).Environment)
    (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (ClassicalOracleModel.empty.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (bank.hGapCode oracles) (bank.hGapRecord oracles)
      (hGapOperator bank environment.quantum) environment Reference state := by
  exact Circuit.execute_sequenceStoreUnitaryRecord
    (bank.lowHadamards.circuit (oracles := oracles) (width := width + 1)) (bankGapCode bank)
    (bank.lowHadamards.record (oracles := oracles) (width := width + 1))
    (slotFoldRecord (bankGapSlot bank) (bankGapSlotRecord bank) (slotPairs width))
    (bank.lowHadamards.operator environment.quantum) (gapOperator bank environment.quantum)
    environment (bank.lowHadamards.executeStoreUnitaryRecord environment)
    (fun ref {_} _ current => paidGapSlots_executeStoreUnitaryRecord bank.scratch
      (readWord bank.order) (readWord bank.zero) (readWord bank.one) bank.suffix
      (readWord bank.oneBit) bank.position bank.qubit bank.openRotation environment
      ref current false) Reference state

private lemma native_execute (environment : (BankModel width oracles).Environment)
    (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (ClassicalOracleModel.empty.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (bank.nativeCode oracles) (bank.nativeRecord oracles)
      (nativeOperator bank environment.quantum) environment Reference state :=
  Circuit.execute_sequenceStoreUnitaryRecord (Circuit.forRange (width + 1) bank.initialXSlot)
    (bank.hGapCode oracles) bank.initialXRecord (bank.hGapRecord oracles)
    (bank.initialXOperator environment.quantum) (hGapOperator bank environment.quantum)
    environment (bank.initialX_executeStoreUnitaryRecord environment)
    (hGap_execute bank environment) Reference state

/-- The actual allocation-free preparation on a bank acts on an arbitrary external Reference. -/
lemma Bank.executeStoreUnitaryRecord (environment : (BankModel width oracles).Environment)
    (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (ClassicalOracleModel.empty.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord bank.circuit bank.record
      (bank.operator environment.quantum) environment Reference state := by
  have actual := Circuit.execute_sequenceStoreUnitaryRecord (bank.seedCode oracles)
    (bank.nativeCode oracles) (bank.seedRecord oracles) (bank.nativeRecord oracles)
    (fun _ => 1) (nativeOperator bank environment.quantum)
    environment (classical_execute bank environment) (native_execute bank environment)
    Reference state
  unfold Circuit.ExecutesStoreUnitaryRecord Bank.record Bank.operator
  simp only [mul_one] at actual
  refine actual.trans ?_
  exact @ExecutionState.executionState_mapClassical_congr _ _ _ _ _ _ _ _ _ _ rfl

end SingleBank

/-- Both actual native banks execute together after copying the same live borrowed order. -/
lemma twoBankPreparation_actual {left right caller : RuntimeCtx .quantum} {width : Nat}
    {oracles : OracleModel} {separate : RuntimeCtx.StorageDisjoint left right}
    {first : Bank left width} {second : Bank right width}
    (placement : BankPlacement separate first second caller)
    (borrowed : CInputRef caller (.unsignedWord (width + 1)))
    (environment : (BankModel width oracles).Environment)
    (Reference : Register)
    {History : Type} [Fintype History]
    (state : State caller Reference (ClassicalOracleModel.empty.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (twoBankPreparation (oracles := oracles) placement borrowed)
      (twoBankPreparationRecord (oracles := oracles) placement borrowed first.record second.record)
      (twoBankPreparationOperator (oracles := oracles) placement borrowed first.record
        (first.operator environment.quantum) (second.operator environment.quantum))
      environment Reference state := by
  let joined := ClassicalOracleModel.ServiceJoin.emptyJoin
  exact twoBankPreparation_executeStoreUnitaryRecord (oracles := oracles) placement borrowed
    first.record second.record (first.operator environment.quantum)
    (second.operator environment.quantum) environment
    (first.executeStoreUnitaryRecord
      ⟨environment.quantum, joined.interpretationLeft environment.classical⟩)
    (second.executeStoreUnitaryRecord
      ⟨environment.quantum, joined.interpretationRight environment.classical⟩)
    Reference state

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
