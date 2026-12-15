/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.Pair
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Space

/-! # Actual two-bank allocation accounts for both live preparation frames -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace OrderPreparation.Runtime

noncomputable section

universe u

private def preparationScratchSpace (geometry : Geometry) : SpacePool .quantum :=
  ((prepareOwnedShapes geometry).map SpacePool.ofShape).sum

/-- The two placed bank bodies share the supplied context and allocate no further cells. -/
lemma prepareOwned_resident_le (geometry : Geometry) (G : Type u) [Group G] [Fintype G]
    {caller : RuntimeCtx .quantum} (before after : List (RuntimeEntry .quantum)) (key : StorageKey)
    (owned : caller.entries = before ++ .ownedLayout key geometry.layout :: after)
    (order : CInputRef caller (.unsignedWord (geometry.orderWidth + 1)))
    (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (path : (prepareOwned geometry G before after key owned order fits).Path) :
    (prepareOwned geometry G before after key owned order fits).peakResidentSpace path ≤
      preparationScratchSpace geometry + caller.residentSpace := by
  unfold prepareOwned withCellsWithQuantumWires
  refine (withCellsWithQuantumWiresFrom_resident_le (model := geometry.model G)
    (Transport.id caller) rfl (prepareOwnedShapes geometry)
    (fun cells distinct lift separated same extension =>
      prepareOwnedBody geometry G before after key owned order fits cells distinct lift separated
        same extension) 0 ?_ path).trans_eq ?_
  · intro inner cells distinct lift separated same extension selected
    apply Circuit.peakResidentSpace_le_of_visited
    intro visit present
    rw [zero_add]
    have exactVisit : visit = inner := List.mem_singleton.mp (by
      change visit ∈ (prepareOwnedBody geometry G before after key owned order fits
        cells distinct lift separated same extension).visitedContexts selected at present
      exact present)
    rw [exactVisit]
  · simp [preparationScratchSpace]

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
