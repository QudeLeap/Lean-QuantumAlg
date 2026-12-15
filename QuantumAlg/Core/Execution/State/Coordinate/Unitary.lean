/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.State.Coordinates
import all QuantumAlg.Core.Execution.Local.Marginals

/-!
# A full unitary block between actual classical coordinate maps

Both classical maps may merge labels. Their exact sums and the inverse quantum
coordinate change remain in the result. No injectivity, normalized input or
separation from a reference register is assumed.
-/

namespace QuantumAlg.ExecutionState

noncomputable section

variable {C D E : Type} [Fintype C] [Fintype D] [Fintype E]
  [DecidableEq D] [DecidableEq E] {R S : Register}

/-- A unitary selected by a relabeled record gives the same full caller-coordinate action.
The complete output record is exactly the composite of both maps, including merged fibers. -/
lemma coordinate_storeUnitary_mapClassical (state : ExecutionState C R)
    (labels : C → D) (basis : R.Index ≃ S.Index)
    (operator : D → UnitaryOperator S) (update : D → E) :
    ((((state.mapClassical labels).reindex basis).applyUnitary operator).mapClassical
      update).reindex basis.symm =
        (state.applyUnitary (fun value =>
          UnitaryOperator.reindex basis.symm (operator (labels value)))).mapClassical
            (update ∘ labels) := by
  have naturality :
      (((state.mapClassical labels).reindex basis).applyUnitary
        operator).reindex basis.symm =
      (((state.mapClassical labels).reindex basis).reindex basis.symm).applyUnitary
        (fun label => UnitaryOperator.reindex basis.symm (operator label)) := by
    apply ExecutionState.ext
    intro entry
    exact DensityOperator.applyUnitary_reindex (operator entry)
      (((state.mapClassical labels).reindex basis).block entry) basis.symm
  calc
    _ = ((((state.mapClassical labels).reindex basis).applyUnitary
        operator).reindex basis.symm).mapClassical update :=
      (coordinate_reindex_mapClassical
        (((state.mapClassical labels).reindex basis).applyUnitary operator)
        basis.symm update).symm
    _ = ((state.mapClassical labels).applyUnitary
        (fun label => UnitaryOperator.reindex basis.symm (operator label))).mapClassical
          update := by
      rw [naturality, coordinate_reindex_inverse]
    _ = _ := by
      rw [applyUnitary_mapClassical, executionState_mapClassical_comp]

/-- A fixed unitary between two actual classical maps gives the same complete caller action.
The output record retains the composite of both maps, including all merged fibers. -/
lemma coordinate_unitary_mapClassical (state : ExecutionState C R)
    (labels : C → D) (basis : R.Index ≃ S.Index)
    (operator : UnitaryOperator S) (update : D → E) :
    ((((state.mapClassical labels).reindex basis).applyUnitary (fun _ => operator)).mapClassical
      update).reindex basis.symm =
        (state.applyUnitary (fun _ => UnitaryOperator.reindex basis.symm operator)).mapClassical
          (update ∘ labels) :=
  coordinate_storeUnitary_mapClassical state labels basis (fun _ => operator) update

end

end QuantumAlg.ExecutionState
