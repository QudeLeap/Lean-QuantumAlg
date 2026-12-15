/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting.QuantumTime
import all QuantumAlg.Core.Base.Depth.Transform

/-! # Actual unitary dependency depth bounded by literal event count -/

namespace QuantumAlg.UnitaryCircuit

noncomputable section

lemma actual_unit_depth_le_card {gates : GateModel} {oracles : OracleModel} {count : Nat}
    {layout : QuantumLayout count} (body : UnitaryCircuit gates oracles layout) :
    body.evaluatedEventDepth (fun _ => 1) ≤ body.eventCost.card := by
  let cardinality : ResourcePool (.quantum gates oracles) →+ Nat :=
    { toFun := Multiset.card
      map_zero' := rfl
      map_add' := Multiset.card_add }
  have mapped := DepthExpr.costEval_mapAddMonoidHom cardinality
    (fun event => ResourcePool.singleton event) body.eventDepth
  have atom : cardinality ∘ (fun event => ResourcePool.singleton event) = fun _ => 1 := by
    funext event
    change (Multiset.replicate 1 event).card = 1
    exact Multiset.card_replicate _ _
  rw [atom] at mapped
  change DepthExpr.costEval (fun _ => 1) body.eventDepth = body.resourcesFromEventDepth.card
    at mapped
  rw [resourcesFromEventDepth_eq_eventCost] at mapped
  exact (DepthExpr.depthEval_le_costEval (fun _ => 1) body.eventDepth).trans_eq mapped

lemma actual_quantumTime_le_card {gates : GateModel} {oracles : OracleModel} {count : Nat}
    {layout : QuantumLayout count} (body : UnitaryCircuit gates oracles layout) :
    body.evaluatedEventDepth Resource.Event.quantumDuration ≤ body.eventCost.card := by
  exact (unitaryCircuit_quantumDuration_eq_unit_depth body .empty .empty).trans_le
    (actual_unit_depth_le_card body)

end
end QuantumAlg.UnitaryCircuit
