/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Resources

/-! # Exact non-word coordinate counts through the actual selected slots -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalRoutines

noncomputable section

/-- Any paid loop contributes the child budget only where its own real path selects that child. -/
lemma selectedSampling_nonclassical_count_le {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {countWidth : Nat}
    (reads : RetryReads ctx countWidth) (capacity : Nat) (label : Fin capacity → Nat)
    (round : Fin capacity → Circuit model ctx ctx) (event : Resource.Event model)
    (outside : ∀ coordinate, .classicalOperation coordinate ≠ event) (bound : Nat)
    (bounded : ∀ slot path, ResourcePool.count event ((round slot).resourcePool path) ≤ bound)
    (path : (selectedSampling reads capacity label round).Path) :
    ResourcePool.count event ((selectedSampling reads capacity label round).resourcePool path) ≤
      selectedCount reads capacity label round path * bound :=
  selectedSampling_event_le reads capacity label round event bound
    (fun slot branch => selectSlot_count_zero_of_not_classical reads (label slot) event
      outside branch)
    bounded path

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
