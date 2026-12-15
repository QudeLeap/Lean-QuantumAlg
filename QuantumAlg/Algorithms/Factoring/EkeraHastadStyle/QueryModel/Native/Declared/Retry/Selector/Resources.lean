/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Selector
import all QuantumAlg.Core.Execution.Circuit.Weighted
import all QuantumAlg.Components.Classical.FirstAccepted.Direct.Optional.Allocation

/-! # Exact native event allowances of the actual selector and result pack -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry

open Execution ClassicalRoutines.FirstAccepted.Direct

noncomputable section

variable (N : Nat)

/-- Optional unpacking and both possible persistent selector writes are reserved per batch. -/
def selectionEventBudget : ResourcePool (model N) :=
  Optional.eventEnvelope (model N) (modulusBits N)

/-- The selected option is packed into the consumed factor cell by one real instruction. -/
def packEvent : Resource.Event (model N) :=
  .classicalOperation (.nominalEncoding (.packOption (modulusBits N)))

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)

private lemma selection_pool (path : (select base noQuantum N).Path) :
    (select base noQuantum N).resourcePool path ≤ selectionEventBudget N :=
  Optional.into_pool_le (model := model N) (.storage (factorRef base noQuantum N).toCStorageRef)
    (selectionRefs base noQuantum N) path

private lemma selection_depth (duration : Resource.Event (model N) → Nat)
    (path : (select base noQuantum N).Path) :
    (select base noQuantum N).depth duration path ≤
      ResourcePool.weightedCount duration (selectionEventBudget N) :=
  Circuit.depth_le_weightedCount_of_pool_le (select base noQuantum N) duration
    (selectionEventBudget N) path (selection_pool base noQuantum N path)


end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry
