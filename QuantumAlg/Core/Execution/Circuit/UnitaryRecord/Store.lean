/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord
import all QuantumAlg.Core.Execution.Basis.Seeded
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Execution.MarginalLaws

/-!
# Complete stored blocks of a proved fixed unitary record

The actual circuit equation supplies its unchanged caller store, complete
path and unitary action. Summing only its internal path retains every
entry of the full quantum-reference block at each original store value.
-/

namespace QuantumAlg.Circuit

noncomputable section

open Execution

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind} {allowAllocation : Bool}

/-- A full store-preserving circuit equation determines its exact store-filtered quantum matrix. -/
lemma unitaryRecord_store_matrix (body : Circuit model ctx ctx allowAllocation)
    (operator : Store ctx → UnitaryOperator ctx.register)
    (path : Store ctx → body.Path) (environment : model.Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (equation : ExecutesStoreUnitaryRecord body (fun store => (store, path store))
      operator environment Reference state) (original : Store ctx) :
    (ExecutionState.filterClassical (body.execute environment Reference state)
      (fun entry => entry.1 = original)).quantumMarginal.matrix =
      (DensityOperator.applyUnitary
        (UnitaryOperator.prodTensor (operator original) (1 : UnitaryOperator Reference))
        (state.filterClassical (fun entry => entry.1 = original)).quantumMarginal).matrix := by
  let update : Store ctx × (model.HiddenState × History) →
      Store ctx × (model.HiddenState × (History × body.Path)) :=
    fun entry => (entry.1, (entry.2.1, (entry.2.2, path entry.1)))
  let acted := state.applyUnitary fun entry => UnitaryOperator.prodTensor
    (operator entry.1) (1 : UnitaryOperator Reference)
  have executed := congrArg
    (fun result : State ctx Reference (model.HiddenState × (History × body.Path)) =>
      ((result.mapClassical (fun entry => entry.1)).block original).matrix) equation
  have composition := congrArg
    (fun result : ExecutionState (Store ctx) (Register.prod ctx.register Reference) =>
      (result.block original).matrix)
    (ExecutionState.executionState_mapClassical_comp acted update (fun entry => entry.1))
  refine (BasisSeeded.store_matrix (body.execute environment Reference state) original).symm.trans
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
