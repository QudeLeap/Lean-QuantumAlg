/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Preparation.Laws
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Algorithm.ExecutionState.Map

/-! # Original classical records of actual zero preparation -/

namespace QuantumAlg.Circuit

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- A supported output keeps the full original Store, service state and history,
with only the actual owned entry and unique preparation path appended. -/
lemma prepareZero_supported_source {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel}
    {ctx : RuntimeCtx .quantum} {count : Nat} (key : StorageKey)
    (layout : QuantumLayout count) (fresh : key ∉ ctx.keys)
    (disjoint : List.Disjoint layout.identities ctx.physicalIdx)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store (ctx.addOwnedLayout key layout fresh disjoint) ×
      (services.HiddenState × (History × Unit)))
    (positive : 0 < (((Circuit.prepareZero (gates := gates) (oracles := oracles)
      (operations := operations) (classicalOracles := services)
      ctx key layout fresh disjoint).execute environment Reference state).block result).mass) :
    ∃ original, 0 < (state.block original).mass ∧
      (original.1.pushOwnedLayout key layout fresh disjoint,
        (original.2.1, (original.2.2, ()))) = result := by
  rw [execute_prepareZero] at positive
  dsimp only [State.prepare, State.mapHistory] at positive
  rw [ExecutionState.executionState_mapClassical_comp_instances
    (result := inferInstance)] at positive
  obtain ⟨original, same, supported⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff _ _ result).mp positive
  refine ⟨original, ?_, same⟩
  exact lt_of_lt_of_eq supported
    (prepareContext_block_mass state key layout fresh disjoint
      (BasisPreparation.zero layout).normalized original)

end

end QuantumAlg.Circuit
