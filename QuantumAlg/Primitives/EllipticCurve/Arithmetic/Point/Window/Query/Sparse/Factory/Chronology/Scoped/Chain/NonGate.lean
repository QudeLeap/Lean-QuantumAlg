/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Chain.Charge
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Resources.NonGate
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Selection.Events

/-! # Literal event inventory of all six measured queries and both measured calls -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
namespace Window.Query.Sparse.Source.WindowProgramData

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup.RuntimeTable.FixedInsertion
open AlgorithmGate (NonGateBound)

def queryChainPool (capacity lowWidth highRemaining : Nat) :
    ResourcePool (Call.Control.model .empty) :=
  ResourcePool.scale 6 (Word.selectedBudget capacity lowWidth highRemaining) +
    ResourcePool.scale 2 (Call.resetFeedbackPool .empty capacity)

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
  (wires : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
    data.physical.bank.layout.wires)
  (roles : ∀ index, (data.feedback.parity index).role = .workspace)

attribute [local irreducible] Circuit.resourcePool

private lemma query_bound (index : Fin 6) :
    NonGateBound (data.physicalScopedQuery wires roles .empty index)
      (Word.selectedBudget capacity lowWidth highRemaining) := by
  have each := Word.selected_nonGatePool_le
    (data.source.parameters index) data.physical.bank wires roles
    data.feedback.parityDistinct data.feedback.outputDistinct
    (Sequence.feedbackResults data.feedback).outsideMask
    (data.source.body params data.physical.within index)
  exact NonGateBound.of_filter each

private lemma chain_count (event : Resource.Event (Call.Control.model .empty))
    (a b : ResourcePool (Call.Control.model .empty)) :
    6 * ResourcePool.count event a + 2 * ResourcePool.count event b =
      ResourcePool.count event (ResourcePool.scale 6 a + ResourcePool.scale 2 b) := by
  rw [ResourcePool.count_add, ResourcePool.count_scale, ResourcePool.count_scale]

lemma physicalScopedChain_nonGate
    (reflect : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum) :
    NonGateBound (data.physicalScopedChain wires roles .empty reflect)
      (queryChainPool capacity lowWidth highRemaining) := by
  intro event valid path
  refine le_trans ?_ (chain_count event (Word.selectedBudget capacity lowWidth highRemaining)
    (Call.resetFeedbackPool .empty capacity)).le
  refine data.scopedChildren_charge_le (services := .empty)
    (ResourcePool.count event)
    (data.physicalScopedQuery wires roles .empty) (ResourcePool.count_add _) ?_
    (ResourcePool.count event (Call.resetFeedbackPool .empty capacity))
    (ResourcePool.count event (Word.selectedBudget capacity lowWidth highRemaining))
    ?_ ?_ reflect path
  · intro body _ selected
    simpa only [ResourcePool.count_zero] using
      NonGateBound.pure (pre := ctx) (ops := BitWord.model)
        (services := .empty) (allocate := false) body event valid selected
  · exact fun kind => data.physical.code_nonGate kind event valid
  · exact fun index => query_bound data wires roles index event valid

end

end Window.Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
