/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Measured.FeedForward
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Store
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord
import all QuantumAlg.Core.Execution.Store.Blocks

/-!
# Actual Z writes followed by a proved fixed correction

The correction's complete execution equation supplies its actual path and
store-selected unitary. The resulting matrix retains every final store,
both reference coordinates and all measurement fibers. The circuit body
is fixed before the measurements and need not enumerate outcome vectors.
-/

namespace QuantumAlg.Circuit

noncomputable section

open Execution

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

variable {gates : GateModel} {oracles : OracleModel}
  {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {allowAllocation : Bool}

/-- A fixed correction with a proved complete record acts on the real measurement fibers. -/
lemma measuredUnitaryRecord_store_entry (readouts : List (ZReadout ctx))
    (body : Circuit (.quantum gates oracles operations services) ctx ctx allowAllocation)
    (operator : Store ctx → UnitaryOperator ctx.register) (path : Store ctx → body.Path)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (equation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      ExecutesStoreUnitaryRecord body (fun store => (store, path store))
        operator environment Reference state)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) (stored : Store ctx)
    (left right : ctx.register.Index) (leftRef rightRef : Reference.Index) :
    (ExecutionState.filterClassical
      ((Circuit.seq (measurementSequence (allowAllocation := allowAllocation) (gates := gates)
        (oracles := oracles) (operations := operations) (classicalOracles := services) readouts)
        body).execute environment Reference state)
      (fun entry => entry.1 = stored)).quantumMarginal.matrix
        (left, leftRef) (right, rightRef) =
      ∑ column : ctx.register.Index, (∑ row : ctx.register.Index,
        operator stored left row *
          (if measurementLabelsAgree readouts row column then
            ExecutionState.weightedMatrixEntry state (fun original =>
              if writeMeasurementPath (allowAllocation := allowAllocation) (gates := gates)
                (oracles := oracles) (operations := operations) (classicalOracles := services)
                readouts original.1
                (measurementBasisPath (allowAllocation := allowAllocation) (gates := gates)
                  (oracles := oracles) (operations := operations) (classicalOracles := services)
                  readouts row) = stored then 1 else 0) (row, leftRef) (column, rightRef)
          else 0)) * star (operator stored right column) := by
  let measured := measurementSequence (allowAllocation := allowAllocation) (gates := gates)
    (oracles := oracles) (operations := operations) (classicalOracles := services) readouts
  have composed := congrArg
    (fun density : DensityOperator (Register.prod ctx.register Reference) =>
      density.matrix (left, leftRef) (right, rightRef))
    (seq_store_marginal measured body environment state stored)
  have selected := congrArg
    (fun matrix : HilbertOperator (Register.prod ctx.register Reference) =>
      matrix (left, leftRef) (right, rightRef))
    (unitaryRecord_store_matrix body operator path environment
      (measured.execute environment Reference state)
      (equation Reference (measured.execute environment Reference state)) stored)
  refine composed.trans (selected.trans ?_)
  rw [DensityOperator.localUnitary_block]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro column _
  apply congrArg (fun entry => entry * star (operator stored right column))
  apply Finset.sum_congr rfl
  intro row _
  apply congrArg (fun entry => operator stored left row * entry)
  exact measurementSequence_store_matrix_entry (allowAllocation := allowAllocation) (gates := gates)
    (oracles := oracles) (operations := operations) (classicalOracles := services)
    readouts environment state stored row column leftRef rightRef

end

end QuantumAlg.Circuit
