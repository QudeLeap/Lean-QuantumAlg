/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization.Prepared
import all QuantumAlg.Core.Execution.Probability
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Execution.Preparation.Laws
import all QuantumAlg.Core.Execution.Reference.Preparation

/-! # Actual single zero allocation transports complete Store events. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Initialization.Prepared
open Execution
open scoped BigOperators
noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A

lemma prepare_store_event_mass (base : RuntimeCtx .quantum) (width : Nat)
    (physical : QubitLayout (encoding width).width) (key : StorageKey)
    (fresh : key ∉ base.keys)
    (disjoint : List.Disjoint physical.toQuantum.identities base.physicalIdx)
    (services : ClassicalOracleModel)
    (environment : (EncodedBit.StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (event : Store (base.addOwnedLayout key physical.toQuantum fresh disjoint) → Bool) :
    let returned := (prepare base width physical key fresh disjoint services).execute
      environment Reference state
    (∑ record, if event record.1 = true then (returned.block record).mass else 0) =
      ∑ record, if event (record.1.pushOwnedLayout key physical.toQuantum fresh disjoint) = true
        then (state.block record).mass else 0 := by
  dsimp only
  rw [← ExecutionState.mapClassical_block_mass, ← ExecutionState.mapClassical_block_mass]
  dsimp only [prepare]
  rw [Circuit.execute_prepareZero]
  dsimp only [State.mapHistory, State.prepare]
  erw [ExecutionState.executionState_mapClassical_comp_instances
      (R := Register.prod (base.addOwnedLayout key physical.toQuantum fresh disjoint).register
        Reference) (result := inferInstance),
    ExecutionState.executionState_mapClassical_comp_instances
      (R := Register.prod (base.addOwnedLayout key physical.toQuantum fresh disjoint).register
        Reference) (result := inferInstance)]
  let prepared := prepareContext state key physical.toQuantum fresh disjoint
    (BasisPreparation.zero physical.toQuantum).normalized
  let observed : Store base × (services.HiddenState × History) → Bool := fun record =>
    event (record.1.pushOwnedLayout key physical.toQuantum fresh disjoint)
  have afterMass := ExecutionState.mapClassical_block_mass prepared observed true
  have beforeMass := ExecutionState.mapClassical_block_mass state observed true
  change ((prepared.mapClassical observed).block true).mass =
    ((state.mapClassical observed).block true).mass
  calc
    _ = ∑ record, if observed record = true then (prepared.block record).mass else 0 := afterMass
    _ = ∑ record, if observed record = true then (state.block record).mass else 0 := by
      simp only [prepared, prepareContext_block_mass]
    _ = _ := beforeMass.symm

end
end Initialization.Prepared
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
