/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Prefix.Selector
import all QuantumAlg.Components.Gates.ClassicalMask.Allocated.Partition
import all QuantumAlg.Components.Gates.Hadamard.Layer
import all QuantumAlg.Core.Execution.Circuit.OwnedLayoutView
import all QuantumAlg.Core.Execution.Time

/-! # Actual paid low-H selections on the original owned wire partition -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

noncomputable section

open Execution.ClassicalWorkspace
open Gate.ClassicalMask

/-- The existing owned target and paid Boolean cells determine the complete physical partition. -/
structure PrefixHadamards (ctx : RuntimeCtx .quantum) (count : Nat) where
  target : OwnedTarget ctx count
  cells : Cells ctx (copyShapes count)
  distinct : cells.Distinct

private abbrev LayerModel (oracles : OracleModel) (width : Nat) :=
  ExecutionModel.quantum (AlgorithmGate.Ratio.model 1 width) oracles BitWord.model

/-- Only the gate grant changes when reusing the canonical allocated native tree for H. -/
private def layerCode {oracles : OracleModel} {width : Nat} :
    {ctx : RuntimeCtx .quantum} → Tree ctx → Circuit (LayerModel oracles width) ctx ctx false
  | _, .empty ctx => Circuit.id (model := LayerModel oracles width) (allowAllocation := false) ctx
  | _, .leaf (.bit flag) target qubit => prefixGate flag target qubit Gate.HOp
  | ctx, .leaf (.outcome flag) target qubit =>
      .ifOutcome flag 1
        (.unitary (AlgorithmGate.Ratio.includeWord
          (Gate.singleQubitAt ctx.quantumLayout oracles Gate.HOp target qubit)))
        (Circuit.id (model := LayerModel oracles width) (allowAllocation := false) ctx)
  | _, .pair separate first second =>
      .parallelQuantum ClassicalOracleModel.ServiceJoin.emptyJoin separate
        (layerCode first) (layerCode second)

/-- The original wire slices retain precisely the matching already-paid Hadamard flag cells. -/
def PrefixHadamards.circuit {oracles : OracleModel} {width count : Nat}
    {ctx : RuntimeCtx .quantum} (layer : PrefixHadamards ctx count) :
    Circuit (LayerModel oracles width) ctx ctx false :=
  .ownedLayoutView layer.target.sliceView
    (.embed (ContextEmbedding.alongPermutation
      (allocatedPartition_covers layer.target layer.cells layer.distinct))
      (layerCode (allocatedTree layer.target layer.cells layer.distinct)))

private lemma layerCode_quantumTime_le_one {oracles : OracleModel} {width : Nat}
    {ctx : RuntimeCtx .quantum} (tree : Tree ctx) :
    ∀ path : (layerCode (oracles := oracles) (width := width) tree).Path,
      (layerCode (oracles := oracles) (width := width) tree).quantumTime path ≤ 1 := by
  induction tree with
  | empty _ =>
    intro _
    exact Nat.zero_le 1
  | leaf selector target qubit =>
    cases selector <;> intro path <;> change Unit ⊕ Unit at path
    all_goals
      cases path with
      | inl ran =>
        cases ran
        exact le_rfl
      | inr skipped =>
        cases skipped
        exact Nat.zero_le 1
  | pair separate first second firstLe secondLe =>
    intro path
    change (layerCode (oracles := oracles) (width := width) first).Path ×
      (layerCode (oracles := oracles) (width := width) second).Path at path
    change (Circuit.parallelQuantum (allowAllocation := false)
      ClassicalOracleModel.ServiceJoin.emptyJoin separate
      (layerCode (oracles := oracles) (width := width) first)
      (layerCode second)).quantumTime path ≤ 1
    rw [Circuit.quantumTime_parallelQuantum]
    exact max_le (firstLe path.1) (secondLe path.2)

/-- A nonempty selected H word uses one layer and every inactive arm uses zero. -/
lemma PrefixHadamards.quantumTime_le_one {oracles : OracleModel} {width count : Nat}
    {ctx : RuntimeCtx .quantum} (layer : PrefixHadamards ctx count)
    (path : (layer.circuit (oracles := oracles) (width := width)).Path) :
    (layer.circuit (oracles := oracles) (width := width)).quantumTime path ≤ 1 := by
  let tree := allocatedTree layer.target layer.cells layer.distinct
  let native := layerCode (oracles := oracles) (width := width) tree
  let body : Circuit (LayerModel oracles width) layer.target.slicedContext
      layer.target.slicedContext false :=
    .embed (ContextEmbedding.alongPermutation
      (allocatedPartition_covers layer.target layer.cells layer.distinct)) native
  calc
    (layer.circuit (oracles := oracles) (width := width)).quantumTime path =
        body.quantumTime path := Circuit.quantumTime_ownedLayoutView (allowAllocation := false)
          layer.target.sliceView body path
    _ = native.quantumTime path :=
      Circuit.quantumTime_embed (allowAllocation := false) (ContextEmbedding.alongPermutation
        (allocatedPartition_covers layer.target layer.cells layer.distinct)) native path
    _ ≤ 1 := layerCode_quantumTime_le_one tree path

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
