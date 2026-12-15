/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Local.Events
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Controlled
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting
import all QuantumAlg.Core.Execution.Composition.Resources

/-! # Non-gate event costs of the fixed local mask instructions -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}

/-- Three independent non-gate coordinate families for the fixed mask syntax. -/
structure NonGateWeights where
  /-- Native labels of actual classical arithmetic and copies. -/
  operations : Resource.ClassicalOpLabel → Nat
  /-- Fresh physical initialization dimensions. -/
  prepares : ℕ+ → Nat
  /-- Actual physical readout dimensions. -/
  measures : ℕ+ → Nat

private def NonGateWeights.weight (weights : NonGateWeights) {oracles : OracleModel}
    {services : ClassicalOracleModel} :
    Resource.Event (.quantum AlgorithmGate.model oracles BitWord.model services) → Nat
  | .classicalOperation coordinate => weights.operations coordinate
  | .preparation dimension => weights.prepares dimension
  | .measurement dimension => weights.measures dimension
  | _ => 0

variable (weights : NonGateWeights)

private abbrev EventModel (oracles : OracleModel) (services : ClassicalOracleModel) :=
  ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model services

private def otherCost {oracles : OracleModel} {services : ClassicalOracleModel}
    {C : RuntimeCtx .quantum}
    (code : Circuit (EventModel oracles services) C C false) (path : code.Path) : Nat :=
  ResourcePool.weightedCount weights.weight (code.resourcePool path)

private lemma otherCost_seq {oracles : OracleModel} {services : ClassicalOracleModel}
    {C : RuntimeCtx .quantum}
    (first second : Circuit (EventModel oracles services) C C false) (path : (first.seq
      second).Path) :
    otherCost weights (first.seq second) path =
      otherCost weights first path.1 + otherCost weights second path.2 := by
  change ResourcePool.weightedCount weights.weight
    (ResourcePool.ofList (first.eventTrace path.1 ++ second.eventTrace path.2)) = _
  rw [ResourcePool.ofList_append, ResourcePool.weightedCount_add]
  rfl

private lemma pureOtherCost
    (word : UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout)
    (path : (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
      (allowAllocation := false) word).Path) :
    otherCost weights (Circuit.unitary word) path = 0 := by
  change ResourcePool.weightedCount weights.weight
    (ResourcePool.ofList (word.eventTrace BitWord.model services)) = 0
  rw [UnitaryCircuit.ofList_eventTrace_eq_eventCost word BitWord.model services]
  apply ResourcePool.weightedCount_eq_zero_of_mem
  intro event present
  cases event with
  | classicalOperation coordinate =>
      have absent := UnitaryCircuit.unitaryCircuit_event_count_classical_context
        word BitWord.model services (.classicalOperation coordinate)
      exact False.elim ((Multiset.count_eq_zero.mp absent) present)
  | preparation dimension =>
      have absent := UnitaryCircuit.unitaryCircuit_event_count_classical_context
        word BitWord.model services (.preparation dimension)
      exact False.elim ((Multiset.count_eq_zero.mp absent) present)
  | measurement dimension =>
      have absent := UnitaryCircuit.unitaryCircuit_event_count_classical_context
        word BitWord.model services (.measurement dimension)
      exact False.elim ((Multiset.count_eq_zero.mp absent) present)
  | _ => rfl

namespace MaskLoad

private lemma paidRange {C : RuntimeCtx .quantum} {oracles : OracleModel}
    {services : ClassicalOracleModel}
    (count : Nat) (step : Fin count → Circuit (EventModel oracles services) C C false)
    (unit : ∀ index path, otherCost weights (step index) path = weights.operations (.bit .copy))
    (path : (Circuit.forRange count step).Path) :
    otherCost weights (Circuit.forRange count step) path = count * weights.operations
      (.bit .copy) := by
  induction count with
  | zero =>
    rw [Nat.zero_mul]
    rfl
  | succ count ih =>
      let continuation := Circuit.forRange count (fun index => step index.succ)
      change (step 0).Path × continuation.Path at path
      obtain ⟨first, later⟩ := path
      exact (otherCost_seq weights (step 0) continuation (first, later)).trans
        ((congrArg₂ Nat.add (unit 0 first)
          (ih _ (fun index => unit index.succ) later)).trans
            ((Nat.add_comm _ _).trans (Nat.succ_mul _ _).symm))

/-- The charged load performs exactly one native copy per original packed bit. -/
lemma code_otherCost {width : Nat} (source : CInputRef ctx (.unsignedWord width))
    (output : Fin width → CWriteRef ctx .bit)
    (path : (code (oracles := oracles) (services := services) source output).Path) :
    otherCost weights (code source output) path = width * weights.operations (.bit .copy) :=
  paidRange weights width (copy source output) (fun _ _ => rfl) path

end MaskLoad

namespace MaskParallel.Tree

private lemma mappedWeight {oracles : OracleModel}
    {fromServices toServices : ClassicalOracleModel}
    (route : Resource.Event (EventModel oracles fromServices) →
      Resource.Event (EventModel oracles toServices))
    (keeps : ∀ e, weights.weight (route e) =
      weights.weight e) (events : List (Resource.Event (EventModel oracles fromServices))) :
    ((events.map route).map weights.weight).sum =
      (events.map weights.weight).sum := by
  rw [List.map_map]
  exact congrArg List.sum (congrArg (fun weight => events.map weight) (funext keeps))

/-- Every possible fixed interval branch contains only the original native quantum operations. -/
lemma otherCost_zero (tree : Tree ctx) (services : ClassicalOracleModel)
    (path : (tree.code (oracles := oracles) services).Path) :
    otherCost weights (tree.code services) path = 0 := by
  induction tree generalizing services with
  | empty ctx => rfl
  | interval node =>
      exact Nat.eq_zero_of_le_zero
        (MaskPair.weightedCount_le node.physical node.sameWires node.left node.right
          node.apart node.first node.second weights.weight path)
  | @pair left right separate first second firstIH secondIH =>
      let join := ClassicalOracleModel.ServiceJoin.rightEmpty services
      let leftCode := first.code (oracles := oracles) services
      let rightCode := second.code (oracles := oracles) .empty
      change leftCode.Path × rightCode.Path at path
      change ResourcePool.weightedCount weights.weight
        (ResourcePool.ofList
          ((leftCode.eventTrace path.1).map (Resource.Event.serviceQuantumLeft join
            AlgorithmGate.model oracles BitWord.model) ++
          (rightCode.eventTrace path.2).map (Resource.Event.serviceQuantumRight join
            AlgorithmGate.model oracles BitWord.model))) = 0
      rw [ResourcePool.weightedCount_ofList, List.map_append, List.sum_append,
        mappedWeight weights _ (fun event => by cases event <;> rfl),
        mappedWeight weights _ (fun event => by cases event <;> rfl)]
      exact congrArg₂ Nat.add
        ((ResourcePool.weightedCount_ofList _ _).symm.trans (firstIH services path.1))
        ((ResourcePool.weightedCount_ofList _ _).symm.trans (secondIH .empty path.2))

end MaskParallel.Tree

namespace MaskPivot

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {count : Nat}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (selector : EncodedBit encoding) (target : Fin count → EncodedBit encoding)
  (outside : ∀ index, selector.wire ≠ (target index).wire) (flags : Fin count → CInputRef ctx .bit)

lemma otherCost_zero (phase : Bool)
    (path : (code (oracles := oracles) (services := services)
      physical sameWires selector target outside flags phase).Path) :
    otherCost weights (code physical sameWires selector target outside flags phase) path = 0 := by
  unfold code at path ⊢
  apply Nat.eq_zero_of_le_zero
  exact MaskSelection.weighted_le _ _ _ _ weights.weight 0
    (fun index selected => (pureOtherCost weights
      (gate physical sameWires selector target outside phase index) selected).le)
    (fun selected => (pureOtherCost weights (UnitaryCircuit.identity _ _ _) selected).le) path

end MaskPivot

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable
