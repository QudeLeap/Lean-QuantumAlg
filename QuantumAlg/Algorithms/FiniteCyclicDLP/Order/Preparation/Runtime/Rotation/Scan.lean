/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Denominator
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Rotation
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Scan.Values
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.Reference.ClassicalTag.Operations

/-! # Actual shifted operands and the first physical rotation after the paid scan -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {capacity slots : Nat}
    {oracles : OracleModel} {services : ClassicalOracleModel}

private abbrev ScanModel (capacity : Nat) (oracles : OracleModel)
    (services : ClassicalOracleModel) :=
  ExecutionModel.quantum (AlgorithmGate.Ratio.model 1 capacity) oracles BitWord.model services

/-- The circuit reads the same two cells after the original order has been copied and shifted. -/
def suffixRotation
    (order : CInputRef ctx (.unsignedWord capacity))
    (suffix : Fin (slots + 1) → CWriteRef ctx (.unsignedWord capacity))
    (one : CInputRef ctx (.unsignedWord 1)) (slot : Fin (slots + 1)) (mode : Fin 3)
    (wire : Fin ctx.systemCount) (qubit : (ctx.quantumLayout.wire wire).dimension = 2) :
    Circuit (ScanModel capacity oracles services) ctx ctx :=
  (suffixScan order suffix).seq (rotation one (readWord (suffix slot)) mode wire qubit)

/-- The paid scan supplies the original positive integer denominator to the placed native gate. -/
lemma suffixRotation_operands
    (order : CInputRef ctx (.unsignedWord capacity))
    (suffix : Fin (slots + 1) → CWriteRef ctx (.unsignedWord capacity))
    (distinct : Function.Injective (fun index => (suffix index).key))
    (one : CInputRef ctx (.unsignedWord 1))
    (fresh : ∀ index, (suffix index).key ∉ one.storageKeys)
    {N : Nat} (expansion : OrderExpansion N) (gap : Fin expansion.gaps)
    (slot : Fin (slots + 1)) (slotValue : slot.val = expansion.ell (leftIndex expansion gap))
    (mode : Fin 3) (wire : Fin ctx.systemCount)
    (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    (store : Store ctx) (orderValue : (store.read order).toNat = N)
    (oneValue : (store.read one).toNat = 1) :
    let chosen := rotationApplication one (readWord (suffix slot)) mode wire qubit
    let result := suffixScanRecord (model := ScanModel capacity oracles services)
      suffix order store
    let words := chosen.readWords result.1
    words.1.val = 1 ∧ words.2.val = denominator expansion gap ∧ 0 < words.2.val ∧
      chosen.localOperator result.1 =
        (Gate.singleQubitApplication ctx.quantumLayout
          (rotYOp (AlgorithmGate.Ratio.modeAngle mode (sourceAngle expansion gap)))
          wire qubit).operator := by
  dsimp only
  have numerator : ((suffixScanRecord (model := ScanModel capacity oracles services)
      suffix order store).1.read one).toNat = 1 := by
    rw [suffixScan_preserves (model := ScanModel capacity oracles services)
      suffix order one fresh store]
    exact oneValue
  have divisor : ((suffixScanRecord (model := ScanModel capacity oracles services)
      suffix order store).1.read (readWord (suffix slot))).toNat = denominator expansion gap := by
    simpa only [orderValue, slotValue, denominator] using
      (suffixScan_value (model := ScanModel capacity oracles services)
        suffix distinct order store slot)
  have positive : 0 < ((suffixScanRecord (model := ScanModel capacity oracles services)
      suffix order store).1.read (readWord (suffix slot))).toNat := by
    rw [divisor]
    exact denominator_pos expansion gap
  refine ⟨numerator, divisor, positive, ?_⟩
  unfold GateModel.Operands.localOperator
  rw [rotationApplication_operator]
  change (Gate.singleQubitApplication ctx.quantumLayout
    (rotYOp (AlgorithmGate.Ratio.modeAngle mode (AlgorithmGate.Ratio.angle
      ((suffixScanRecord (model := ScanModel capacity oracles services)
        suffix order store).1.read one).toNat
      ((suffixScanRecord (model := ScanModel capacity oracles services)
        suffix order store).1.read (readWord (suffix slot))).toNat))) wire qubit).operator = _
  simp only [numerator, divisor, sourceAngle_eq_integer_angle,
    AlgorithmGate.Ratio.angle, Nat.cast_one]

/-- The actual complete record uses the original source rotation on each returned scan block. -/
lemma suffixRotation_block
    (order : CInputRef ctx (.unsignedWord capacity))
    (suffix : Fin (slots + 1) → CWriteRef ctx (.unsignedWord capacity))
    (distinct : Function.Injective (fun index => (suffix index).key))
    (one : CInputRef ctx (.unsignedWord 1))
    (fresh : ∀ index, (suffix index).key ∉ one.storageKeys)
    {N : Nat} (expansion : OrderExpansion N) (gap : Fin expansion.gaps)
    (slot : Fin (slots + 1)) (slotValue : slot.val = expansion.ell (leftIndex expansion gap))
    (mode : Fin 3) (wire : Fin ctx.systemCount)
    (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    (environment : (ScanModel capacity oracles services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (entry : Store ctx × (services.HiddenState × History))
    (orderValue : (entry.1.read order).toNat = N) (oneValue : (entry.1.read one).toNat = 1) :
    let scan := suffixScan (model := ScanModel capacity oracles services) order suffix
    let chosen := rotationApplication one (readWord (suffix slot)) mode wire qubit
    let after := suffixScanRecord (model := ScanModel capacity oracles services) suffix order
      entry.1
    let words := chosen.readWords after.1
    let middle := (after.1, (entry.2.1, (entry.2.2, after.2)))
    let final := (after.1, (entry.2.1, (entry.2.2, (after.2, words))))
    let physical := (Gate.singleQubitApplication ctx.quantumLayout
      (rotYOp (AlgorithmGate.Ratio.modeAngle mode (sourceAngle expansion gap))) wire qubit).operator
    ((suffixRotation order suffix one slot mode wire qubit).execute
      environment Reference state).block final =
    DensityOperator.applyUnitary
      (UnitaryOperator.prodTensor physical (1 : UnitaryOperator Reference))
      ((scan.execute environment Reference state).block middle) := by
  dsimp only
  let scan := suffixScan (model := ScanModel capacity oracles services) order suffix
  let gate : Circuit (ScanModel capacity oracles services) ctx ctx :=
    rotation one (readWord (suffix slot)) mode wire qubit
  let chosen := rotationApplication one (readWord (suffix slot)) mode wire qubit
  let after := suffixScanRecord (model := ScanModel capacity oracles services) suffix order entry.1
  let words := chosen.readWords after.1
  let middle := (after.1, (entry.2.1, (entry.2.2, after.2)))
  let assoc : (services.HiddenState × ((History × scan.Path) × gate.Path)) ≃
      (services.HiddenState × (History × (scan.Path × gate.Path))) :=
    (Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _)
  let history : services.HiddenState × (History × (scan.Path × gate.Path)) :=
    (entry.2.1, (entry.2.2, (after.2, words)))
  let middleState := scan.execute environment Reference state
  have applied : gate.execute environment Reference middleState =
      chosen.execute (service := services) middleState :=
    Circuit.execute_operandGate chosen environment Reference middleState
  have literal := suffixRotation_operands (oracles := oracles) (services := services)
    order suffix distinct one fresh expansion gap slot slotValue mode wire qubit entry.1
    orderValue oneValue
  have block := chosen.gateOperands_execute_chosen_block (service := services) middleState middle
  have operator := literal.2.2.2
  apply DensityOperator.ext
  funext row column
  change (((scan.seq gate).execute environment Reference state).block (after.1, history)).matrix
    row column = _
  rw [Circuit.execute_seq, applied]
  let rotated := chosen.execute (service := services) middleState
  change (((rotated.mapHistory assoc).block (after.1, history)).matrix row column) = _
  refine (State.mapHistory_equiv_entry rotated assoc after.1 history row column).trans ?_
  change (rotated.block (chosen.record (service := services) middle)).matrix row column = _
  rw [block]
  change (DensityOperator.applyUnitary
    (UnitaryOperator.prodTensor (chosen.localOperator after.1) (1 : UnitaryOperator Reference))
    (middleState.block middle)).matrix row column = _
  rw [operator]

/-- The complete paid scan and the physically selected rotation retain their own trace entries. -/
lemma suffixRotation_eventTrace
    (order : CInputRef ctx (.unsignedWord capacity))
    (suffix : Fin (slots + 1) → CWriteRef ctx (.unsignedWord capacity))
    (one : CInputRef ctx (.unsignedWord 1)) (slot : Fin (slots + 1)) (mode : Fin 3)
    (wire : Fin ctx.systemCount) (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    (store : Store ctx) :
    let scan := suffixScan (model := ScanModel capacity oracles services) order suffix
    let chosen := rotationApplication one (readWord (suffix slot)) mode wire qubit
    let paid := suffixRotation (oracles := oracles) (services := services)
      order suffix one slot mode wire qubit
    let after := suffixScanRecord (model := ScanModel capacity oracles services)
      suffix order store
    paid.eventTrace (after.2, chosen.readWords after.1) =
      scan.eventTrace after.2 ++ [.gate .singleQubit] := by
  dsimp only
  unfold suffixRotation rotation
  simp only [Circuit.eventTrace]
  rfl

/-- One fixed three-slot scan reads the first active denominator of either original order. -/
lemma suffixScan_six_seven
    (order : CInputRef ctx (.unsignedWord 4))
    (suffix : Fin 4 → CWriteRef ctx (.unsignedWord 4))
    (distinct : Function.Injective (fun index => (suffix index).key))
    (six seven : Store ctx) (sixValue : (six.read order).toNat = 6)
    (sevenValue : (seven.read order).toNat = 7) :
    let sixRecord := suffixScanRecord (model := ScanModel 4 oracles services) suffix order six
    let sevenRecord := suffixScanRecord (model := ScanModel 4 oracles services) suffix order seven
    (sixRecord.1.read (readWord (suffix 1))).toNat = 3 ∧
      (sevenRecord.1.read (readWord (suffix 0))).toNat = 7 := by
  dsimp only
  constructor
  · have actual := suffixScan_value (model := ScanModel 4 oracles services)
      suffix distinct order six 1
    rw [sixValue] at actual
    exact actual.trans (by decide)
  · have actual := suffixScan_value (model := ScanModel 4 oracles services)
      suffix distinct order seven 0
    rw [sevenValue] at actual
    exact actual.trans (by decide)

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
