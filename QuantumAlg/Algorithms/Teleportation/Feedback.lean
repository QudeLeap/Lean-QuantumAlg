/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Teleportation.Construction
import all QuantumAlg.Algorithms.Teleportation.Native.Words
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Base.UnitaryCircuit
import all QuantumAlg.Core.Execution.Classical.Composition.Unitary
import all QuantumAlg.Core.Execution.Selected.Conditional
import all QuantumAlg.Core.Execution.Measured.StoreUnitary
import all QuantumAlg.Core.Base.Gate.Unitary.Reindex

/-! # Exact complete record of the two fixed single-block correction arms

The stored measurements select X then Z on Bob's original physical qubit.
Both real finite paths and every joint reference block are retained.
-/

namespace QuantumAlg.QuantumTeleportation.Block

open Execution Gate

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

private def observed (index : Fin 2) (store : Store context) : Bool :=
  decide ((store.read (.vectorGet resultInput index)).toFin = 1)

private def armRecord (index : Fin 2) (operator : UnitaryOperator (Qubits 1))
    (store : Store context) : Store context × (feedbackArm index operator).Path :=
  (store, if observed index store then Sum.inl () else Sum.inr ())

private def armOperator (index : Fin 2) (operator : UnitaryOperator (Qubits 1))
    (environment : model.Environment) (store : Store context) :
    UnitaryOperator context.register :=
  (if observed index store then correctionGate operator else correctionIdle).matrix
    environment.quantum

private lemma arm_execute (index : Fin 2) (operator : UnitaryOperator (Qubits 1))
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State context Reference (model.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (feedbackArm index operator) (armRecord index operator)
      (armOperator index operator environment) environment Reference state := by
  exact (Circuit.ifOutcomeUnitary_execute (allowAllocation := false)
    (.vectorGet resultInput index) 1 (correctionGate operator) correctionIdle
      environment state).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)

private def feedbackPath (store : Store context) : feedbackCode.Path :=
  ((armRecord 1 XOp store).2, (armRecord 0 ZOp store).2)

/-- The actual recorded correction implements the original full Bob operator. -/
lemma feedback_execute_selected (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State context Reference (model.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord feedbackCode (fun store => (store, feedbackPath store))
      (fun store => armOperator 0 ZOp environment store * armOperator 1 XOp environment store)
      environment Reference state :=
  Circuit.execute_sequenceStoreUnitaryRecord (feedbackArm 1 XOp) (feedbackArm 0 ZOp)
    (armRecord 1 XOp) (armRecord 0 ZOp) (armOperator 1 XOp environment)
    (armOperator 0 ZOp environment) environment
    (@arm_execute 1 XOp environment) (@arm_execute 0 ZOp environment) Reference state

private lemma observed_eq_mask (index : Fin 2) (store : Store context) :
    observed index store = QubitReadouts.mask (store.read resultInput) index := by
  unfold observed QubitReadouts.mask
  change decide (((store.read resultInput).get index).toFin = 1) =
    decide (((store.read resultInput).get index).toFin.val = 1)
  exact decide_eq_decide.mpr ⟨fun same => congrArg Fin.val same, fun same => Fin.ext same⟩

private lemma armOperator_reindex (index : Fin 2) (operator : UnitaryOperator (Qubits 1))
    (environment : model.Environment) (store : Store context) :
    armOperator index operator environment store =
      UnitaryOperator.reindex (basisOfEqualWires layout context.quantumLayout
        layout_wires_eq_context)
        ((if QubitReadouts.mask (store.read resultInput) index then
          Gate.singleQubitAt layout .empty operator 2 rfl
          else UnitaryCircuit.identity AlgorithmGate.model .empty layout).matrix
            environment.quantum) := by
  unfold armOperator
  rw [observed_eq_mask]
  by_cases set : QubitReadouts.mask (store.read resultInput) index
  · simp only [set, ite_true, correctionGate, onContext, unitaryOfEqualWires_matrix]
  · have unset := Bool.eq_false_of_not_eq_true set
    simp only [unset, Bool.false_eq_true, ite_false, correctionIdle, onContext,
      unitaryOfEqualWires_matrix]

private lemma feedbackOperator_eq_original (environment : model.Environment)
    (store : Store context) :
    armOperator 0 ZOp environment store * armOperator 1 XOp environment store =
      ((selectedCorrection (store.read resultInput)).matrix environment.quantum) := by
  rw [armOperator_reindex, armOperator_reindex, selectedCorrection, onContext,
    unitaryOfEqualWires_matrix, correctionWord, UnitaryCircuit.seq_matrix,
    UnitaryOperator.unitaryOperator_reindex_mul]

/-- The matching matrix uses both actual correction arms in their original order. -/
lemma feedback_store_matrix (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State context Reference (model.HiddenState × History)) (stored : Store context) :
    (ExecutionState.filterClassical (feedbackCode.execute environment Reference state)
      (fun entry => entry.1 = stored)).quantumMarginal.matrix =
      (DensityOperator.applyUnitary
        (UnitaryOperator.prodTensor
          ((selectedCorrection (stored.read resultInput)).matrix environment.quantum)
          (1 : UnitaryOperator Reference))
        (state.filterClassical (fun entry => entry.1 = stored)).quantumMarginal).matrix := by
  have fixed := Circuit.unitaryRecord_store_matrix feedbackCode _ feedbackPath environment state
    (feedback_execute_selected environment Reference state) stored
  simpa only [feedbackOperator_eq_original] using fixed

end

end QuantumAlg.QuantumTeleportation.Block
