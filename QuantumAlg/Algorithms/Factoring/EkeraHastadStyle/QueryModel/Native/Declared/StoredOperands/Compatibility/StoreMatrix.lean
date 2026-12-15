/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Support
import all QuantumAlg.Core.Execution.Classical.Composition
import all QuantumAlg.Core.Execution.Basis.Seeded
import all QuantumAlg.Core.Execution.MarginalLaws

/-! # Whole Store fibers of an actual Store-preserving finite path -/

namespace QuantumAlg.Circuit

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind} {allowAllocation : Bool}

/-- The actual unitary on a complete Store fiber does not depend on its history representation. -/
lemma HasStoreUnitaryRecordOn.preservingStore_matrix
    {code : Circuit model ctx ctx allowAllocation}
    {record : Store ctx → Store ctx × code.Path}
    {operator : Store ctx → UnitaryOperator ctx.register} {environment : model.Environment}
    (execution : HasStoreUnitaryRecordOn (fun _ => True) code record operator environment)
    (keeps : ∀ store, (record store).1 = store)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) (original : Store ctx) :
    ((((code.execute environment Reference state).filterClassical
      fun entry => entry.1 = original).quantumMarginal).matrix) =
      (DensityOperator.applyUnitary
        (UnitaryOperator.prodTensor (operator original) (1 : UnitaryOperator Reference))
        (state.filterClassical (fun entry => entry.1 = original)).quantumMarginal).matrix := by
  let update : Store ctx × (model.HiddenState × History) →
      Store ctx × (model.HiddenState × (History × code.Path)) :=
    fun entry => (entry.1, (entry.2.1, (entry.2.2, (record entry.1).2)))
  let acted := state.applyUnitary fun entry => UnitaryOperator.prodTensor
    (operator entry.1) (1 : UnitaryOperator Reference)
  have equation : code.execute environment Reference state = acted.mapClassical update := by
    refine (execution Reference state (fun _ _ => trivial)).trans ?_
    exact ExecutionState.executionState_mapClassical_congr _ (funext fun entry => by
      simp only [update, keeps])
  have executed := congrArg
    (fun result : State ctx Reference (model.HiddenState × (History × code.Path)) =>
      ((result.mapClassical Prod.fst).block original).matrix) equation
  have composition := congrArg
    (fun result : ExecutionState (Store ctx) (Register.prod ctx.register Reference) =>
      (result.block original).matrix)
    (ExecutionState.executionState_mapClassical_comp acted update Prod.fst)
  refine (BasisSeeded.store_matrix (code.execute environment Reference state) original).symm.trans
    (executed.trans (composition.trans ?_))
  let part := state.filterClassical (fun entry => entry.1 = original)
  let chosen := UnitaryOperator.prodTensor (operator original) (1 : UnitaryOperator Reference)
  have fixed :
      (∑ entry : Store ctx × (model.HiddenState × History),
        if entry.1 = original then (acted.block entry).matrix else 0) =
        ∑ entry : Store ctx × (model.HiddenState × History),
          (DensityOperator.applyUnitary chosen (part.block entry)).matrix := by
    apply Finset.sum_congr rfl
    intro entry _
    by_cases same : entry.1 = original
    · simp only [acted, ExecutionState.applyUnitary_block, part,
        ExecutionState.filterClassical_block, same, ite_true, chosen]
    · simp only [part, ExecutionState.filterClassical_block, same, ite_false,
        DensityOperator.applyUnitary_matrix, DensityOperator.zero_matrix,
        Matrix.mul_zero, Matrix.zero_mul]
  exact fixed.trans (congrArg DensityOperator.matrix
    (ExecutionState.fixedUnitary_quantumMarginal part chosen))

end

end QuantumAlg.Circuit
