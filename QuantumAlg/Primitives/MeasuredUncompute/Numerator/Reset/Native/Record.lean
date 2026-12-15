/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MeasuredUncompute.Numerator.Reset.Native.Physical
import all QuantumAlg.Primitives.MeasuredUncompute.Numerator.Reset.Native
import all QuantumAlg.Primitives.MeasuredUncompute.Numerator.Reset
import all QuantumAlg.Components.Gates.ClassicalMask.Selected
import all QuantumAlg.Core.Base.Tensor.Reference
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Store
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Execution.Interpret.Laws

/-! # Complete records and reference fibers of the fixed numerator mask -/

namespace QuantumAlg.MeasuredUncompute.NumeratorReset.Native

open Execution Gate.ClassicalMask NumeratorMeasurement
open ZReset.BankParallel.Correction

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private def path : ∀ (width : Nat) (allowAllocation : Bool), Store (context width) →
    (Native.code width allowAllocation).Path
  | 0, _, _ => ()
  | width + 1, _, store =>
      roleSelectedPath (wires (width + 1)) (qubits (width + 1)) (outcomes (width + 1))
        (distinct (width + 1)) .empty .empty .empty store

private abbrev model := ExecutionModel.quantum AlgorithmGate.model .empty

private def chosenOperator (width : Nat) (environment : model.Environment)
    (store : Store (context width)) : UnitaryOperator (context width).register :=
  (NumeratorRuntime.program width
    (NumeratorReset.member width (store.read (input width)))).matrix environment.quantum

private lemma zero_operator (environment : model.Environment) (store : Store (context 0)) :
    chosenOperator 0 environment store = 1 := by
  refine (selectedOperator_eq_member 0 environment.quantum store).symm.trans ?_
  exact (roleSelectedOperator_physical_fold (wires 0) (qubits 0) (outcomes 0) (distinct 0)
    environment.quantum store).trans rfl

/-- The native arms keep the caller Store, prior History and arbitrary quantum Reference. -/
lemma execute_record (width : Nat) (allowAllocation : Bool)
    (environment : model.Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State (context width) Reference (model.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (Native.code width allowAllocation)
      (fun store => (store, path width allowAllocation store))
      (chosenOperator width environment) environment Reference state := by
  unfold Circuit.ExecutesStoreUnitaryRecord
  cases width with
  | zero =>
      have tensorUnit : UnitaryOperator.prodTensor (1 : UnitaryOperator (context 0).register)
          (1 : UnitaryOperator Reference) = 1 := by
        apply Subtype.ext
        rw [unitaryOperator_prodTensor_identity]
        change Matrix.kroneckerMap (fun x y : ℂ => x * y)
          (1 : HilbertOperator (context 0).register) (1 : HilbertOperator Reference) = 1
        exact Matrix.one_kronecker_one
      have untouched : (state.applyUnitary fun entry => UnitaryOperator.prodTensor
          (chosenOperator 0 environment entry.1) (1 : UnitaryOperator Reference)) = state := by
        apply ExecutionState.ext
        intro entry
        rw [ExecutionState.applyUnitary_block, zero_operator, tensorUnit]
        exact DensityOperator.applyUnitary_one (state.block entry)
      rw [untouched]
      exact (Circuit.execute_id (allowAllocation := allowAllocation) environment state).trans
        (ExecutionState.executionState_mapClassical_congr state rfl)
  | succ width =>
      have actual := roleCorrection_execute_selected
        (allowAllocation := allowAllocation) (wires (width + 1)) (qubits (width + 1))
        (outcomes (width + 1)) (distinct (width + 1)) .empty .empty .empty
        environment Reference state
      refine actual.trans ?_
      apply Tree.selected_map_congr state
      · funext entry
        exact congrArg (fun operator : UnitaryOperator (context (width + 1)).register =>
          UnitaryOperator.prodTensor operator (1 : UnitaryOperator Reference))
          (selectedOperator_eq_member (width + 1) environment.quantum entry.1)
      · rfl

/-- The same actual retained Store's complete density follows its selected native matrix. -/
lemma store_matrix (width : Nat) (allowAllocation : Bool)
    (environment : model.Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State (context width) Reference (model.HiddenState × History))
    (stored : Store (context width)) :
    (ExecutionState.filterClassical
      ((Native.code width allowAllocation).execute environment Reference state)
      (fun entry => entry.1 = stored)).quantumMarginal.matrix =
      (DensityOperator.applyUnitary
        (UnitaryOperator.prodTensor (chosenOperator width environment stored)
          (1 : UnitaryOperator Reference))
        (state.filterClassical (fun entry => entry.1 = stored)).quantumMarginal).matrix :=
  Circuit.unitaryRecord_store_matrix (Native.code width allowAllocation)
    (chosenOperator width environment) (path width allowAllocation) environment state
    (execute_record width allowAllocation environment state) stored

end

end QuantumAlg.MeasuredUncompute.NumeratorReset.Native
