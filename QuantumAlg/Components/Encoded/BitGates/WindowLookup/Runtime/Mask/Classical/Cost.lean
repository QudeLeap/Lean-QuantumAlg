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

/-! # Only the actual source copies contribute classical operations in the selected mask -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}

private def classicalCost {model : ExecutionModel} {C : RuntimeCtx model.kind}
    (code : Circuit model C C false) (path : code.Path) : Nat :=
  ResourcePool.weightedCount Resource.Event.classicalOperationWeight (code.resourcePool path)

private lemma classicalCost_seq {model : ExecutionModel} {C : RuntimeCtx model.kind}
    (first second : Circuit model C C false) (path : (first.seq second).Path) :
    classicalCost (first.seq second) path =
      classicalCost first path.1 + classicalCost second path.2 := by
  change ResourcePool.weightedCount Resource.Event.classicalOperationWeight
    (ResourcePool.ofList (first.eventTrace path.1 ++ second.eventTrace path.2)) = _
  rw [ResourcePool.ofList_append, ResourcePool.weightedCount_add]
  rfl

private lemma pureClassicalCost
    (word : UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout)
    (path : (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
      (allowAllocation := false) word).Path) :
    classicalCost (Circuit.unitary word) path = 0 := by
  change ResourcePool.weightedCount Resource.Event.classicalOperationWeight
    (ResourcePool.ofList (word.eventTrace BitWord.model services)) = 0
  rw [UnitaryCircuit.ofList_eventTrace_eq_eventCost word BitWord.model services]
  apply ResourcePool.weightedCount_eq_zero_of_mem
  intro event present
  cases event with
  | classicalOperation coordinate =>
      have absent := UnitaryCircuit.unitaryCircuit_event_count_classical_context
        word BitWord.model services (.classicalOperation coordinate)
      exact False.elim ((Multiset.count_eq_zero.mp absent) present)
  | _ => rfl

namespace MaskLoad

private lemma paidRange {model : ExecutionModel} {C : RuntimeCtx model.kind}
    (count : Nat) (step : Fin count → Circuit model C C false)
    (unit : ∀ index path, classicalCost (step index) path = 1)
    (path : (Circuit.forRange count step).Path) :
    classicalCost (Circuit.forRange count step) path = count := by
  induction count with
  | zero => rfl
  | succ count ih =>
      let continuation := Circuit.forRange count (fun index => step index.succ)
      change (step 0).Path × continuation.Path at path
      obtain ⟨first, later⟩ := path
      exact (classicalCost_seq (step 0) continuation (first, later)).trans
        ((congrArg₂ Nat.add (unit 0 first)
          (ih _ (fun index => unit index.succ) later)).trans (Nat.add_comm 1 count))

/-- The charged load performs exactly one native copy per original packed bit. -/
lemma code_classicalCost {width : Nat} (source : CInputRef ctx (.unsignedWord width))
    (output : Fin width → CWriteRef ctx .bit)
    (path : (code (oracles := oracles) (services := services) source output).Path) :
    classicalCost (code source output) path = width :=
  paidRange width (copy source output) (fun _ _ => rfl) path

end MaskLoad

namespace MaskParallel.Tree

private lemma mappedWeight {M N : ExecutionModel} (route : Resource.Event M → Resource.Event N)
    (keeps : ∀ e, Resource.Event.classicalOperationWeight (route e) =
      Resource.Event.classicalOperationWeight e) (events : List (Resource.Event M)) :
    ((events.map route).map Resource.Event.classicalOperationWeight).sum =
      (events.map Resource.Event.classicalOperationWeight).sum := by
  rw [List.map_map]
  exact congrArg List.sum (congrArg (fun weight => events.map weight) (funext keeps))

/-- Every possible fixed interval branch contains only the original native quantum operations. -/
lemma classicalCost_zero (tree : Tree ctx) (services : ClassicalOracleModel)
    (path : (tree.code (oracles := oracles) services).Path) :
    classicalCost (tree.code services) path = 0 := by
  induction tree generalizing services with
  | empty ctx => rfl
  | interval node =>
      exact Nat.eq_zero_of_le_zero
        (MaskPair.weightedCount_le node.physical node.sameWires node.left node.right
          node.apart node.first node.second Resource.Event.classicalOperationWeight path)
  | @pair left right separate first second firstIH secondIH =>
      let join := ClassicalOracleModel.ServiceJoin.rightEmpty services
      let leftCode := first.code (oracles := oracles) services
      let rightCode := second.code (oracles := oracles) .empty
      change leftCode.Path × rightCode.Path at path
      change ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        (ResourcePool.ofList
          ((leftCode.eventTrace path.1).map (Resource.Event.serviceQuantumLeft join
            AlgorithmGate.model oracles BitWord.model) ++
          (rightCode.eventTrace path.2).map (Resource.Event.serviceQuantumRight join
            AlgorithmGate.model oracles BitWord.model))) = 0
      rw [ResourcePool.weightedCount_ofList, List.map_append, List.sum_append,
        mappedWeight _ (fun event => by cases event <;> rfl),
        mappedWeight _ (fun event => by cases event <;> rfl)]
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

lemma classicalCost_zero (phase : Bool)
    (path : (code (oracles := oracles) (services := services)
      physical sameWires selector target outside flags phase).Path) :
    classicalCost (code physical sameWires selector target outside flags phase) path = 0 := by
  unfold code at path ⊢
  apply Nat.eq_zero_of_le_zero
  exact MaskSelection.weighted_le _ _ _ _ Resource.Event.classicalOperationWeight 0
    (fun index selected => (pureClassicalCost
      (gate physical sameWires selector target outside phase index) selected).le)
    (fun selected => (pureClassicalCost (UnitaryCircuit.identity _ _ _) selected).le) path

end MaskPivot

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable
