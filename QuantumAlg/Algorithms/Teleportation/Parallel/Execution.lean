/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Teleportation.Parallel.Readout
import all QuantumAlg.Algorithms.Teleportation.Parallel.Readout
import all QuantumAlg.Algorithms.Teleportation.Parallel.Construction
import all QuantumAlg.Algorithms.Teleportation.Parallel.Geometry
import all QuantumAlg.Core.Execution.Measured.FeedForward
import all QuantumAlg.Core.Execution.Store.Blocks
import all QuantumAlg.Algorithms.Teleportation.Parallel.Feedback.Matrix.Original
import all QuantumAlg.Core.Execution.Measured.StoreUnitary

/-!
# Full store and reference entries of the actual teleportation execution

This equation observes the single native interpreter. Its initial native
word, actual projective writes, complete final store and selected correction
all come from that same circuit [dW19, qcnotes.tex:790,802,804]. The reference
indices remain arbitrary, and no diagonalization of the unknown state is
performed. The stored selector is subsequently identified with the actual
measurement path by the readout lemmas.
-/

namespace QuantumAlg.QuantumTeleportation.Parallel

noncomputable section

open Execution
open scoped BigOperators

local instance {α : Type} : DecidableEq α := Classical.decEq α
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

/-- Every final store retains the full quantum-reference matrix of its actual measured branch. -/
lemma code_store_entry
    (environment : model.Environment) (count : Nat) {Reference : Register} {History : Type}
    [Fintype History] (state : State (context count) Reference (model.HiddenState × History))
    (stored : Store (context count)) (left right : (context count).register.Index)
    (leftRef rightRef : Reference.Index) :
    (ExecutionState.filterClassical (((code count).execute environment) Reference state)
      (fun entry => entry.1 = stored)).quantumMarginal.matrix
        (left, leftRef) (right, rightRef) =
      let alice : State (context count) Reference (model.HiddenState × (History × Unit)) :=
        ((Circuit.unitary (allowAllocation := false) (operations := .empty)
          (classicalOracles := .empty) (onContext count (aliceWord count))).execute environment)
            Reference state
      ∑ column : (context count).register.Index,
        (∑ row : (context count).register.Index,
          ((selectedCorrection count (stored.read (resultInput count))).matrix
            environment.quantum) left row *
            (if Circuit.measurementLabelsAgree (readouts count) row column then
              ExecutionState.weightedMatrixEntry alice (fun original =>
                if writtenStore count original.1 row = stored then 1 else 0)
                  (row, leftRef) (column, rightRef)
            else 0)) *
          star (((selectedCorrection count (stored.read (resultInput count))).matrix
            environment.quantum) right column)
    := by
  let first : Circuit model (context count) (context count) false :=
    .unitary (onContext count (aliceWord count))
  let measurement : Circuit model (context count) (context count) false :=
    Circuit.measurementSequence (readouts count)
  let feedback := Feedback.code count .empty .empty .empty
  let afterAlice := first.execute environment Reference state
  let measured := measurement.execute environment Reference afterAlice
  let entry (density : DensityOperator ((context count).register.prod Reference)) :=
    density.matrix (left, leftRef) (right, rightRef)
  have entered := congrArg entry
    (Circuit.seq_store_marginal first (measurement.seq feedback) environment state stored)
  have observed := congrArg entry
    (Circuit.seq_store_marginal measurement feedback environment afterAlice stored)
  have fixed := Circuit.unitaryRecord_store_matrix feedback
    (Feedback.selectedOperator count environment.quantum)
    (Feedback.selectedPath count .empty .empty .empty)
    environment measured (Feedback.code_execute_selected count environment Reference measured)
    stored
  refine entered.trans (observed.trans ((congrFun (congrFun fixed (left, leftRef))
    (right, rightRef)).trans ?_))
  rw [Feedback.selectedOperator_eq_original, DensityOperator.localUnitary_block]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro column _
  apply congrArg (fun value =>
    value * star (((selectedCorrection count (stored.read (resultInput count))).matrix
      environment.quantum) right column))
  apply Finset.sum_congr rfl
  intro row _
  apply congrArg (fun value =>
    ((selectedCorrection count (stored.read (resultInput count))).matrix
      environment.quantum) left row * value)
  exact Circuit.measurementSequence_store_matrix_entry (allowAllocation := false)
    (gates := AlgorithmGate.model) (oracles := .empty) (operations := .empty)
    (classicalOracles := .empty) (readouts count) environment
    afterAlice stored row column leftRef rightRef

end

end QuantumAlg.QuantumTeleportation.Parallel
