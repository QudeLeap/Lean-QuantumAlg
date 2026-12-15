/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.Sample.Budget
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Selector.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Reuse.Reset.Resources
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting
import all QuantumAlg.Primitives.ShortDLP.Oracle.Stage

/-!
# Native query coordinates of the declared oracle, reset and selector

The original quantum member has one grant at its declared group coordinate.
The actual fixed reset and the retained first-success selector have none.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Finite
namespace Cleanup

open Execution

noncomputable section

private lemma count_zero_of_le {execution : ExecutionModel}
    (event : Resource.Event execution) {actual allowance : ResourcePool execution}
    (bounded : actual ≤ allowance) (zero : ResourcePool.count event allowance = 0) :
    ResourcePool.count event actual = 0 :=
  Nat.eq_zero_of_le_zero (zero ▸ ResourcePool.le_iff_count.mp bounded event)

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat)

private abbrev groupQuery : Resource.Event (model N) :=
  .oracle .groupOperation

private lemma reset_zero (path : (resetBank base noQuantum N).Path) :
    ResourcePool.count (groupQuery N)
      ((resetBank base noQuantum N).resourcePool path) = 0 := by
  apply count_zero_of_le _ (declaredReuse_reset_resourcePool_le base noQuantum N path)
  simp [resetEventBudget, ZReset.Bank.envelope, ZReset.eventEnvelope]

private lemma member_query : ResourcePool.count (groupQuery N)
    (memberEventBudget N) = 1 := by
  have word := UnitaryCircuit.unitaryCircuit_event_count_classical_context
    (ShortDLP.DeclaredStage.circuit N (Native.parameters N) 1 1)
    BitWord.model .empty (groupQuery N)
  have exactWord := word.trans
    (ShortDLP.DeclaredStage.circuit_groupQueryCount N (Native.parameters N) 1 1)
  change ResourcePool.count (groupQuery N)
    ((ShortDLP.DeclaredStage.prepare N (Native.parameters N)).eventCost BitWord.model .empty +
      (ResourcePool.singleton (model := model N) (groupQuery N) +
        (ShortDLP.DeclaredStage.readout N (Native.parameters N)).eventCost
          BitWord.model .empty)) = 1 at exactWord
  simp only [memberEventBudget, ResourcePool.count_add]
  simpa using exactWord

private lemma select_zero (path : (Retry.select base noQuantum N).Path) :
    ResourcePool.count (groupQuery N)
      ((Retry.select base noQuantum N).resourcePool path) = 0 := by
  apply count_zero_of_le _ (Retry.selection_pool base noQuantum N path)
  simp [Retry.selectionEventBudget, ClassicalRoutines.FirstAccepted.Direct.Optional.eventEnvelope,
    ClassicalRoutines.FirstAccepted.Direct.copyTrace]


end

end Cleanup
end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Finite
