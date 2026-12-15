/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Bit
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Classical
import all QuantumAlg.Core.Execution.Classical.Composition.Unitary

/-! # Complete selected execution of one physical gap -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

noncomputable section

open Execution

private abbrev GapModel (oracles : OracleModel) (operations : ClassicalOpModel)
    (capacity : Nat) :=
  ExecutionModel.quantum (AlgorithmGate.Ratio.model 1 capacity) oracles operations

variable {ctx : RuntimeCtx .quantum} {capacity : Nat} {oracles : OracleModel}
    {operations : ClassicalOpModel}
    (active first : CInputRef ctx .bit)
    (full opened : Circuit (GapModel oracles operations capacity) ctx ctx false)
    (hadamards : UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout)
    (fullRecord : Store ctx → Store ctx × full.Path)
    (openRecord : Store ctx → Store ctx × opened.Path)

local notation "rotationArms" =>
  Circuit.ifBit (model := GapModel oracles operations capacity) (pre := ctx) (post := ctx)
    first full opened
local notation "rotationRecord" =>
  Circuit.ifBitStoreRecord (model := GapModel oracles operations capacity) (ctx := ctx)
    first full opened fullRecord openRecord
local notation "hadamardCode" => Circuit.unitary
  (ctx := ctx) (allowAllocation := false) (operations := operations)
  (classicalOracles := ClassicalOracleModel.empty)
  (AlgorithmGate.Ratio.includeWord (numeratorWidth := 1) (denominatorWidth := capacity) hadamards)
local notation "skipCode" =>
  Circuit.id (model := GapModel oracles operations capacity) (allowAllocation := false) ctx

/-- The nested fixed arms retain the whole chosen path, even when the slot is inactive. -/
def gapCodeRecord (store : Store ctx) :
    Store ctx × (gapCode active first full opened hadamards).Path := by
  unfold gapCode
  exact Circuit.ifBitStoreRecord (model := GapModel oracles operations capacity) (ctx := ctx)
    active (Circuit.seq rotationArms hadamardCode) skipCode
    (Circuit.sequenceStoreRecord rotationArms hadamardCode rotationRecord (fun next => (next, ())))
    (fun next => (next, ())) store

/-- When both rotation arms preserve their inputs, the entire selected word keeps that Store. -/
lemma gapCodeRecord_store (fullKeeps : ∀ store, (fullRecord store).1 = store)
    (openKeeps : ∀ store, (openRecord store).1 = store) (store : Store ctx) :
    (gapCodeRecord active first full opened hadamards fullRecord openRecord store).1 = store := by
  have rotationKeeps (input : Store ctx) : (rotationRecord input).1 = input := by
    simp only [Circuit.ifBitStoreRecord_store, fullKeeps, openKeeps, ite_self]
  change (Circuit.ifBitStoreRecord active (Circuit.seq rotationArms hadamardCode) skipCode
    (Circuit.sequenceStoreRecord rotationArms hadamardCode rotationRecord (fun next => (next, ())))
    (fun next => (next, ())) store).1 = store
  rw [Circuit.ifBitStoreRecord_store]
  change (if (store.read active).toBool then (rotationRecord store).1 else store) = store
  rw [rotationKeeps, ite_self]

/-- The actual conditional executes the chosen rotation followed by the same Hadamard word. -/
lemma gapCode_executeStoreUnitaryRecord
    (fullOperator openOperator : Store ctx → UnitaryOperator ctx.register)
    (environment : (GapModel oracles operations capacity).Environment)
    (fullActual : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (ClassicalOracleModel.empty.HiddenState × History)),
      Circuit.ExecutesStoreUnitaryRecord full fullRecord fullOperator environment Reference state)
    (openActual : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (ClassicalOracleModel.empty.HiddenState × History)),
      Circuit.ExecutesStoreUnitaryRecord opened openRecord openOperator environment Reference state)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (ClassicalOracleModel.empty.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (gapCode active first full opened hadamards)
      (gapCodeRecord active first full opened hadamards fullRecord openRecord)
      (fun store => if (store.read active).toBool then
        hadamards.matrix environment.quantum *
          (if (store.read first).toBool then fullOperator store else openOperator store)
        else 1) environment Reference state := by
  let selected := Circuit.execute_ifBitStoreUnitaryRecord full opened first fullRecord openRecord
    fullOperator openOperator environment fullActual openActual
  have appendH (Ref : Register) {H : Type} [Fintype H]
      (input : State ctx Ref (ClassicalOracleModel.empty.HiddenState × H)) :
      Circuit.ExecutesStoreUnitaryRecord (Circuit.seq rotationArms hadamardCode)
        (Circuit.sequenceStoreRecord rotationArms hadamardCode rotationRecord
          (fun next => (next, ())))
        (fun store => hadamards.matrix environment.quantum *
          (if (store.read first).toBool then fullOperator store else openOperator store))
        environment Ref input := by
    unfold Circuit.ExecutesStoreUnitaryRecord
    refine Circuit.execute_sequenceStoreUnitaryRecord rotationArms hadamardCode rotationRecord
      (fun next => (next, ()))
      (fun store => if (store.read first).toBool then fullOperator store else openOperator store)
      (fun _ => hadamards.matrix environment.quantum) environment ?_ ?_ Ref input
    · intro ref prior finite current
      exact selected ref current
    · intro ref prior finite current
      rw [Circuit.execute_unitary, AlgorithmGate.Ratio.includeWord_matrix]
      exact ExecutionState.executionState_mapClassical_congr _ rfl
  have skipActual (Ref : Register) {H : Type} [Fintype H]
      (input : State ctx Ref (ClassicalOracleModel.empty.HiddenState × H)) :
      Circuit.ExecutesStoreUnitaryRecord skipCode (fun next => (next, ())) (fun _ => 1)
        environment Ref input :=
    Circuit.HasStoreUnitaryRecordOn.of_classical (fun _ => True) skipCode
      (fun next => (next, ())) environment
      (by
        intro ref prior finite current
        exact (Circuit.execute_id_mapClassical (allowAllocation := false)
          environment ref current).trans (ExecutionState.executionState_mapClassical_congr _ rfl))
      Ref input (fun _ _ => trivial)
  unfold gapCode gapCodeRecord
  exact Circuit.execute_ifBitStoreUnitaryRecord (Circuit.seq rotationArms hadamardCode)
    skipCode active
    (Circuit.sequenceStoreRecord rotationArms hadamardCode rotationRecord (fun next => (next, ())))
    (fun next => (next, ())) _ (fun _ => 1) environment appendH skipActual Reference state

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
