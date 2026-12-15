/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Preparation.Seed
import all QuantumAlg.Core.Execution.Basis.Seeded.Admission

/-!
# Actual zero preparation before an existing complete basis seed

The existing register and external reference remain in the interpreter's
actual tensor coordinates. Fresh systems are the specified zero basis,
rather than an arbitrary encoded prefix. Every complete returned classical
block retains its service state and the new preparation path.
-/

namespace QuantumAlg.Execution

noncomputable section

open scoped BigOperators

local instance {A : Type} : DecidableEq A := Classical.decEq A

private lemma prepareContext_seeded_diagonal
    {ctx : RuntimeCtx .quantum} {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference History) (oldSeed : ctx.register.Index)
    (seeded : BasisSeeded.Holds oldSeed state) {count : Nat}
    (key : StorageKey) (layout : QuantumLayout count) (fresh : key ∉ ctx.keys)
    (disjoint : List.Disjoint layout.identities ctx.physicalIdx)
    (entry : Store ctx × History)
    (row : (ctx.addOwnedLayout key layout fresh disjoint).register.Index)
    (reference : Reference.Index)
    (outside : row ≠ preparedLocalBasisEquiv ctx key layout fresh disjoint
      ((BasisPreparation.zero layout).value, oldSeed)) :
    ((prepareContext state key layout fresh disjoint
      (BasisPreparation.zero layout).normalized).block entry).matrix
        (row, reference) (row, reference) = 0 := by
  obtain ⟨⟨newBasis, oldBasis⟩, rfl⟩ :=
    (preparedLocalBasisEquiv ctx key layout fresh disjoint).surjective row
  have actual := prepareContext_joined_entry state key layout fresh disjoint
    (BasisPreparation.zero layout).normalized entry newBasis newBasis
    (oldBasis, reference) (oldBasis, reference)
  by_cases newZero : newBasis = (BasisPreparation.zero layout).value
  · have oldOutside : oldBasis ≠ oldSeed := by
      intro equal
      exact outside (congrArg (preparedLocalBasisEquiv ctx key layout fresh disjoint)
        (Prod.ext newZero equal))
    exact actual.trans (by
      rw [BasisSeeded.block_diagonal_zero oldSeed state seeded entry oldBasis oldOutside
        reference, mul_zero])
  · exact actual.trans (by simp only [BasisPreparation.normalized,
      NormalizedVector.ket_apply, ite_eq_right newZero, zero_mul])

end

end QuantumAlg.Execution

namespace QuantumAlg.Circuit

noncomputable section

open Execution
open scoped BigOperators

local instance {A : Type} : DecidableEq A := Classical.decEq A

/-- One real preparation appends a zero prefix to the old complete seed on every output block. -/
lemma prepareZero_preserves_seed
    {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel}
    {ctx : RuntimeCtx .quantum} {count : Nat}
    (key : StorageKey) (layout : QuantumLayout count) (fresh : key ∉ ctx.keys)
    (disjoint : List.Disjoint layout.identities ctx.physicalIdx)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (oldSeed : ctx.register.Index) (seeded : BasisSeeded.Holds oldSeed state) :
    BasisSeeded.Holds
      (preparedLocalBasisEquiv ctx key layout fresh disjoint
        ((BasisPreparation.zero layout).value, oldSeed))
      ((Circuit.prepareZero (gates := gates) (oracles := oracles)
        (operations := operations) (classicalOracles := services)
        ctx key layout fresh disjoint).execute environment Reference state) := by
  let preparation := BasisPreparation.zero layout
  let prepared := prepareContext state key layout fresh disjoint preparation.normalized
  let update := fun entry : Store ctx × (services.HiddenState × History) =>
    (entry.1.pushOwnedLayout key layout fresh disjoint, (entry.2.1, (entry.2.2, ())))
  have reshaped :
      (state.prepare key layout fresh disjoint preparation).mapHistory
          (fun record => (record.1.1, (record.1.2, record.2))) =
        prepared.mapClassical update := by
    simp only [State.prepare, State.mapHistory,
      ExecutionState.executionState_mapClassical_comp, Function.comp_def]
    exact ExecutionState.executionState_mapClassical_congr _ rfl
  have execution := (execute_prepareZero (gates := gates) (oracles := oracles)
    (operations := operations) (classicalOracles := services)
    environment state key layout fresh disjoint).trans reshaped
  apply BasisSeeded.of_block_marginal_support
  intro result row outside
  rw [DensityOperator.marginalLeft_matrix]
  apply Finset.sum_eq_zero
  intro reference _
  have actual := congrArg
    (fun output : State (ctx.addOwnedLayout key layout fresh disjoint)
        Reference (services.HiddenState × (History × Unit)) =>
      (output.block result).matrix (row, reference) (row, reference)) execution
  refine actual.trans ?_
  rw [ExecutionState.mapClassical_block_matrix, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro original _
  split
  · exact prepareContext_seeded_diagonal state oldSeed seeded key layout fresh disjoint
      original row reference outside
  · rfl

end

end QuantumAlg.Circuit
