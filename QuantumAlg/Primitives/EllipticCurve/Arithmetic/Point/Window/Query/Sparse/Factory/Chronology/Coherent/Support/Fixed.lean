/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.Reference.Preservation
import all QuantumAlg.Core.Execution.Instrument.Support

/-! # A fixed actual circuit preserves every absent reference coordinate -/

namespace QuantumAlg.Execution

noncomputable section

open scoped ComplexOrder BigOperators

private lemma joint_diagonal_zero_of_reference
    {C : Type} [Fintype C] {R Reference : Register}
    (state : ExecutionState C (R.prod Reference)) (reference : Reference.Index)
    (zero : state.referenceMarginal.matrix reference reference = 0)
    (key : C) (basis : R.Index) :
    (state.block key).matrix (basis, reference) (basis, reference) = 0 := by
  rw [ExecutionState.referenceMarginal_entry] at zero
  have nonnegative (localBasis : R.Index) :
      0 ≤ state.quantumMarginal.matrix (localBasis, reference) (localBasis, reference) :=
    state.quantumMarginal.positive.diag_nonneg
  have term : state.quantumMarginal.matrix (basis, reference) (basis, reference) ≤ 0 :=
    (Finset.single_le_sum (fun localBasis _ => nonnegative localBasis)
      (Finset.mem_univ basis)).trans_eq zero
  have total : (∑ returned : C, (state.block returned).matrix
      (basis, reference) (basis, reference)) = 0 := by
    simpa only [ExecutionState.quantumMarginal, Matrix.sum_apply] using
      le_antisymm term (nonnegative basis)
  have component := Finset.single_le_sum
    (fun returned _ => (state.block returned).positive.diag_nonneg (i := (basis, reference)))
    (Finset.mem_univ key)
  exact le_antisymm (component.trans_eq total) (state.block key).positive.diag_nonneg

private lemma reference_diagonal_zero_of_joint
    {C : Type} [Fintype C] {R Reference : Register}
    (state : ExecutionState C (R.prod Reference)) (reference : Reference.Index)
    (zero : ∀ key basis, (state.block key).matrix (basis, reference) (basis, reference) = 0) :
    state.referenceMarginal.matrix reference reference = 0 := by
  rw [ExecutionState.referenceMarginal_entry]
  apply Finset.sum_eq_zero
  intro basis _
  simp only [ExecutionState.quantumMarginal, Matrix.sum_apply]
  exact Finset.sum_eq_zero (fun key _ => zero key basis)

private lemma same_context_reference_supported {ctx : RuntimeCtx .quantum}
    {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
    {services : ClassicalOracleModel} {allowAllocation : Bool}
    (code : Circuit (.quantum gates oracles operations services) ctx ctx allowAllocation)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment) :
    ReferenceSupported code environment := by
  intro Reference allowed History _ state supported result coordinates absent
  have initial := reference_diagonal_zero_of_joint state coordinates.2
    (fun key basis => supported key (basis, coordinates.2) absent)
  have actual := code.execute_referenceMarginal_of_same_context environment rfl state
  have returned := (congrArg (fun marginal : DensityOperator Reference =>
    marginal.matrix coordinates.2 coordinates.2) actual).trans initial
  exact joint_diagonal_zero_of_reference (code.execute environment Reference state)
    coordinates.2 returned result coordinates.1

private lemma fixed_circuit_reference_supported {ctx : RuntimeCtx .quantum}
    {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
    {services : ClassicalOracleModel}
    (code : Circuit (.quantum gates oracles operations services) ctx ctx false)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment) :
    ReferenceSupported code environment :=
  same_context_reference_supported code environment

end

end QuantumAlg.Execution
