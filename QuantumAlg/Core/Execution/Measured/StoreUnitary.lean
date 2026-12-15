/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord
import all QuantumAlg.Core.Execution.Basis.Seeded
import all QuantumAlg.Core.Execution.MarginalLaws

/-! # Complete store blocks of a fixed unitary record

The actual complete circuit selects its unitary on the original store.
When execution preserves the store, a fixed final-store block is conjugated
by its exact selected operator, with all reference entries preserved.
-/

namespace QuantumAlg.Circuit

open Execution

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind} {allowAllocation : Bool}

/-- An actual store-preserving record conjugates the complete selected store block. -/
lemma unitaryRecord_store_matrix
    (code : Circuit model ctx ctx allowAllocation)
    (operator : Store ctx → UnitaryOperator ctx.register)
    (path : Store ctx → code.Path) (environment : model.Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (executed : ExecutesStoreUnitaryRecord code (fun store => (store, path store))
      operator environment Reference state)
    (stored : Store ctx) :
    (ExecutionState.filterClassical (code.execute environment Reference state)
      (fun entry => entry.1 = stored)).quantumMarginal.matrix =
      (DensityOperator.applyUnitary
        (UnitaryOperator.prodTensor (operator stored) (1 : UnitaryOperator Reference))
        (state.filterClassical (fun entry => entry.1 = stored)).quantumMarginal).matrix := by
  let update : Store ctx × (model.HiddenState × History) →
      Store ctx × (model.HiddenState × (History × code.Path)) :=
    fun entry => (entry.1, (entry.2.1, (entry.2.2, path entry.1)))
  let acted := state.applyUnitary fun entry =>
    UnitaryOperator.prodTensor (operator entry.1) (1 : UnitaryOperator Reference)
  have observed := congrArg
    (fun result : State ctx Reference (model.HiddenState × (History × code.Path)) =>
      ((result.mapClassical (fun entry => entry.1)).block stored).matrix) executed
  have regrouped := congrArg
    (fun result : ExecutionState (Store ctx) (ctx.register.prod Reference) =>
      (result.block stored).matrix)
    (ExecutionState.executionState_mapClassical_comp acted update (fun entry => entry.1))
  refine (BasisSeeded.store_matrix (code.execute environment Reference state) stored).symm.trans
    (observed.trans (regrouped.trans ?_))
  let part := state.filterClassical (fun entry => entry.1 = stored)
  let selected := UnitaryOperator.prodTensor (operator stored) (1 : UnitaryOperator Reference)
  have check :
      (∑ entry : Store ctx × (model.HiddenState × History),
        if entry.1 = stored then (acted.block entry).matrix else 0) =
        ∑ entry : Store ctx × (model.HiddenState × History),
          (DensityOperator.applyUnitary selected (part.block entry)).matrix := by
    apply Finset.sum_congr rfl
    intro entry _
    by_cases same : entry.1 = stored
    · simp only [acted, ExecutionState.applyUnitary_block, part,
        ExecutionState.filterClassical_block, same, ite_true, selected]
    · simp only [part, ExecutionState.filterClassical_block, same, ite_false,
        DensityOperator.applyUnitary_matrix, DensityOperator.zero_matrix,
        Matrix.mul_zero, Matrix.zero_mul]
  exact check.trans (congrArg DensityOperator.matrix
    (ExecutionState.fixedUnitary_quantumMarginal part selected))

end

end QuantumAlg.Circuit
