/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Measurement.Matrix
import all QuantumAlg.Core.Execution.Store.Blocks
import all QuantumAlg.Core.Execution.Reference.Unitary
import all QuantumAlg.Core.Execution.Classical.Branch
import all QuantumAlg.Core.Algorithm.ExecutionState

/-!
# Full matrix entries of actual Z writes and classical feed-forward

The existing measurement sequence writes each real Z outcome to its
classical result cell. The following existing branch reads the resulting
store and executes its selected unitary program. The equation retains
every final store and both arbitrary local and reference coordinates;
it therefore keeps the relative phases needed by measured arithmetic
[dW19, qcnotes.tex:5405,5409,5420].

No result is supplied independently of execution. The actual writes,
selection and unitary all come from the same composed circuit.
-/

namespace QuantumAlg

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

namespace ExecutionState

/-- Selecting classical blocks is exactly the corresponding indicator-weighted full entry. -/
lemma filterClassical_matrix_weighted {C : Type} [Fintype C] {R : Register}
    (state : ExecutionState C R) (predicate : C → Prop) [DecidablePred predicate]
    (left right : R.Index) :
    (state.filterClassical predicate).quantumMarginal.matrix left right =
      weightedMatrixEntry state (fun value => if predicate value then 1 else 0) left right := by
  change (∑ value : C, (if predicate value then state.block value else
    DensityOperator.zero R).matrix) left right = _
  simp only [weightedMatrixEntry, Matrix.sum_apply, apply_ite DensityOperator.matrix,
    Matrix.ite_apply, DensityOperator.zero_matrix, Matrix.zero_apply, ite_mul, one_mul, zero_mul]

end ExecutionState

namespace Circuit

variable {allowAllocation : Bool}

variable {gates : GateModel} {oracles : OracleModel}
  {operations : ClassicalOpModel} {classicalOracles : ClassicalOracleModel}

open Execution

/-- Each final store has the full quantum block selected by its actual ordered Z writes. -/
lemma measurementSequence_store_matrix_entry {ctx : RuntimeCtx .quantum}
    (readouts : List (ZReadout ctx))
    (environment : (ExecutionModel.quantum gates oracles operations classicalOracles).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (classicalOracles.HiddenState × History))
    (stored : Store ctx)
    (left right : ctx.register.Index) (leftRef rightRef : Reference.Index) :
    (ExecutionState.filterClassical ((measurementSequence (allowAllocation := allowAllocation)
      (gates := gates) (oracles := oracles)
      (operations := operations) (classicalOracles := classicalOracles) readouts).execute
      environment Reference state)
      (fun entry => entry.1 = stored)).quantumMarginal.matrix
        (left, leftRef) (right, rightRef) =
      if measurementLabelsAgree readouts left right then
        ExecutionState.weightedMatrixEntry state (fun original =>
          if writeMeasurementPath (allowAllocation := allowAllocation) (gates := gates) (oracles :=
            oracles)
            (operations := operations) (classicalOracles := classicalOracles)
            readouts original.1
            (measurementBasisPath (allowAllocation := allowAllocation) (gates := gates) (oracles :=
              oracles)
              (operations := operations) (classicalOracles := classicalOracles)
              readouts left) =
            stored then 1 else 0) (left, leftRef) (right, rightRef)
      else 0 := by
  rw [ExecutionState.filterClassical_matrix_weighted,
    measurementSequence_weightedMatrixEntry]

end Circuit

end

end QuantumAlg
