/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Prefix.Hadamard.Record
import all QuantumAlg.Core.Execution.Composition.Resources

/-! # The actual paid prefix layer only uses the fixed positioned H instructions -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Gate.ClassicalMask

noncomputable section

variable {oracles : OracleModel} {width : Nat}

private def prefixHEvent : Resource.Event (LayerModel oracles width) :=
  .gate AlgorithmGate.Coordinate.singleQubit

private def prefixHCount (gate : AlgorithmGate.Coordinate)
    (pool : ResourcePool (LayerModel oracles width)) : Nat :=
  ResourcePool.count (.gate (model := LayerModel oracles width) gate) pool

private lemma prefixH_tree_trace {ctx : RuntimeCtx .quantum} (tree : Tree ctx) :
    ∀ path : (layerCode (oracles := oracles) (width := width) tree).Path,
      ∃ uses ≤ tree.width, (layerCode (oracles := oracles) (width := width) tree).eventTrace
        path = List.replicate uses prefixHEvent := by
  induction tree with
  | empty ctx =>
    intro path
    exact ⟨0, Nat.le_refl 0, rfl⟩
  | leaf input target qubit =>
    cases input <;> intro path <;> change Unit ⊕ Unit at path
    all_goals
      cases path with
      | inl ran =>
        cases ran
        exact ⟨1, Nat.le_refl 1, rfl⟩
      | inr skipped =>
        cases skipped
        exact ⟨0, Nat.zero_le 1, rfl⟩
  | pair separate first second firstTrace secondTrace =>
    intro path
    change (layerCode (oracles := oracles) (width := width) first).Path ×
      (layerCode (oracles := oracles) (width := width) second).Path at path
    obtain ⟨firstUses, firstWithin, firstEvents⟩ := firstTrace path.1
    obtain ⟨secondUses, secondWithin, secondEvents⟩ := secondTrace path.2
    refine ⟨firstUses + secondUses, Nat.add_le_add firstWithin secondWithin, ?_⟩
    let join := ClassicalOracleModel.ServiceJoin.emptyJoin
    let gates := AlgorithmGate.Ratio.model 1 width
    change ((layerCode (oracles := oracles) (width := width) first).eventTrace path.1).map
        (Resource.Event.serviceQuantumLeft join gates oracles BitWord.model) ++
      ((layerCode (oracles := oracles) (width := width) second).eventTrace path.2).map
        (Resource.Event.serviceQuantumRight join gates oracles BitWord.model) = _
    rw [firstEvents, secondEvents, List.map_replicate, List.map_replicate, List.replicate_add]
    rfl

/-- All selected H arms are bounded by the actual number of positioned leaves. -/
lemma PrefixHadamards.gateCounts {ctx : RuntimeCtx .quantum} {count : Nat}
    (layer : PrefixHadamards ctx count)
    (path : (layer.circuit (oracles := oracles) (width := width)).Path) :
    let pool := (layer.circuit (oracles := oracles) (width := width)).resourcePool path
    prefixHCount .singleQubit pool ≤ count ∧
      prefixHCount .cnot pool = 0 := by
  let tree := allocatedTree layer.target layer.cells layer.distinct
  let native := layerCode (oracles := oracles) (width := width) tree
  let place := layerPlacement layer
  let body : Circuit (LayerModel oracles width) layer.target.slicedContext
      layer.target.slicedContext false := .embed place native
  let callerCode := layer.circuit (oracles := oracles) (width := width)
  have actualPool : callerCode.resourcePool path = native.resourcePool path :=
    (Circuit.resourcePool_ownedLayoutView (allowAllocation := false)
      layer.target.sliceView body path).trans
      (Circuit.resourcePool_embed (allowAllocation := false) place native path)
  dsimp only
  rw [actualPool]
  obtain ⟨uses, within, events⟩ := prefixH_tree_trace tree path
  change prefixHCount .singleQubit (ResourcePool.ofList (native.eventTrace path)) ≤
    count ∧ prefixHCount .cnot (ResourcePool.ofList (native.eventTrace path)) = 0
  rw [events, ResourcePool.ofList_replicate]
  unfold prefixHCount
  rw [ResourcePool.count_scale, ResourcePool.count_scale]
  change uses * ResourcePool.count prefixHEvent (ResourcePool.singleton prefixHEvent) ≤ count ∧
    uses * ResourcePool.count (.gate (model := LayerModel oracles width)
      AlgorithmGate.Coordinate.cnot) (ResourcePool.singleton prefixHEvent) = 0
  have different : (.gate (model := LayerModel oracles width)
      AlgorithmGate.Coordinate.cnot) ≠ prefixHEvent := by
    intro impossible
    unfold prefixHEvent at impossible
    cases impossible
  rw [ResourcePool.count_singleton_self, ResourcePool.count_singleton_of_ne different,
    Nat.mul_one, Nat.mul_zero]
  exact ⟨within.trans_eq (allocatedTree_width layer.target layer.cells layer.distinct), rfl⟩

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
