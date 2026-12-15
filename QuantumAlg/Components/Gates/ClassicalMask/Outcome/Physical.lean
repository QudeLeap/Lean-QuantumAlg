/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Outcome.Scope
public import QuantumAlg.Components.Gates.ClassicalMask.OwnedTarget.Operator
import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Scope
import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Leaves
import all QuantumAlg.Components.Gates.ClassicalMask.Operator.Physical
import all QuantumAlg.Components.Gates.ClassicalMask.Operator.Scope
import all QuantumAlg.Components.Gates.ClassicalMask.Operator.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.OwnedTarget.Operator
import all QuantumAlg.Core.Execution.Context.OwnedLayoutView
import Mathlib.Data.List.FinRange

/-!
# The complete real outcome mask on the original owned physical bank

Every actual finite-two outcome selects its original physical X or identity.
The equality is between full unitary operators, including phase and every
spectator system. Neither width nor high-position values are restricted.
-/

namespace QuantumAlg.Gate.ClassicalMask

open Execution

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

/-- Actual measurement cells discharge the partition's physical membership conditions. -/
private lemma outcomeTree_selected_native {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width)
    (output : Fin width → CWriteRef ctx (.finite 2))
    (distinct : Function.Injective (fun index => (output index).key))
    {oracles : OracleModel} (environment : oracles.Interpretation)
    (store : Store target.slicedContext) :
    UnitaryOperator.reindex
        (ContextEmbedding.alongPermutation
          (outcomePartition_covers target output distinct)).basis.symm
        (UnitaryOperator.prodTensor
          (Tree.selectedOperator environment (outcomeTree target output distinct)
            ((ContextEmbedding.alongPermutation
              (outcomePartition_covers target output distinct)).store store).1)
          (1 : UnitaryOperator (ContextEmbedding.alongPermutation
            (outcomePartition_covers target output distinct)).frame.register)) =
      nativeProduct environment store (outcomeLeaves target output)
        (fun _ member _ inLeaf => outcomeLeaves_entries_present target output
          (List.mem_flatMap.mpr ⟨_, member, inLeaf⟩)) :=
  maskPartition_selected_native _ _ _ _ environment store


private lemma outcomeLeaf_original_native {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (output : Fin width → CWriteRef ctx (.finite 2))
    (index : Fin width)
    (present : (outcomeLeaf target output index).entries ⊆ target.slicedContext.entries)
    {oracles : OracleModel} (environment : oracles.Interpretation) (store : Store ctx) :
    ownedViewOperator target.sliceView
        ((outcomeLeaf target output index).nativeOperator present environment
          (target.sliceView.store store)) =
      if decide ((store.read (.storage (output index).toCStorageRef)).toFin = 1) then
        (Gate.singleQubitAt ctx.quantumLayout oracles Gate.XOp (target.contextPosition index)
          (target.ownedTarget_contextPosition_qubit index)).matrix environment
      else 1 := by
  have sameInput : Leaf.placedStorage (outcomeLeaf target output index) present =
      target.sliceView.storage (output index).toCStorageRef :=
    CStorageRef.storageRef_eq_of_key _ _ rfl
  have sameWire : ctx.quantumLayout.wire (target.contextPosition index) =
      target.slicedContext.quantumLayout.wire
        (Leaf.placedPosition (outcomeLeaf target output index) present) :=
    (target.ownedTarget_contextPosition_wire index).trans
      (Leaf.placedPosition_wire (outcomeLeaf target output index) present).symm
  have sameTest : (outcomeLeaf target output index).form.test
      ((target.sliceView.store store).read (.storage
        (Leaf.placedStorage (outcomeLeaf target output index) present))) =
      decide ((store.read (.storage (output index).toCStorageRef)).toFin = 1) :=
    ownedView_test target.sliceView (outcomeLeaf target output index).form
      (Leaf.placedStorage (outcomeLeaf target output index) present)
      (output index).toCStorageRef sameInput store
  unfold Leaf.nativeOperator
  rw [sameTest]
  split_ifs
  · exact ownedViewOperator_native target.sliceView _ _ sameWire _ _ environment
  · exact ownedViewOperator_one target.sliceView

/-- The real correction's selected operator is exactly the independent native mask on the original
bank, reading every actual outcome and preserving the full spectator register and phase. -/
public lemma outcomeSelectedOperator_eq_nativeMaskOperator
    {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (output : Fin width → CWriteRef ctx (.finite 2))
    (distinct : Function.Injective (fun index => (output index).key)) {oracles : OracleModel}
    (environment : oracles.Interpretation) (store : Store ctx) :
    outcomeSelectedOperator target output distinct environment store =
      target.nativeMaskOperator environment
        (fun index => decide ((store.read (.storage (output index).toCStorageRef)).toFin = 1)) := by
  unfold outcomeSelectedOperator embeddedSelectedOperator Tree.liftSelectedOperator
  rw [outcomeTree_selected_native]
  let operator (index : Fin width) : UnitaryOperator ctx.register :=
    if decide ((store.read (.storage (output index).toCStorageRef)).toFin = 1) then
      (Gate.singleQubitAt ctx.quantumLayout oracles Gate.XOp (target.contextPosition index)
        (target.ownedTarget_contextPosition_qubit index)).matrix environment
    else 1
  have present : ∀ leaf ∈ (List.finRange width).map (outcomeLeaf target output),
      leaf.entries ⊆ target.slicedContext.entries := by
    intro leaf member
    obtain ⟨index, _, rfl⟩ := List.mem_map.mp member
    exact outcomeLeaf_entries_present target output index
  have each (index : Fin width) (member : index ∈ List.finRange width) :
      ownedViewOperator target.sliceView
          ((outcomeLeaf target output index).nativeOperator
            (present _ (List.mem_map.mpr ⟨index, member, rfl⟩)) environment
              (target.sliceView.store store)) = operator index :=
    outcomeLeaf_original_native target output index _ environment store
  have combined := nativeProduct_map_original target.sliceView environment store
    (outcomeLeaf target output) operator (List.finRange width) present each
  simpa only [outcomeLeaves, List.ofFn_eq_map, OwnedTarget.nativeMaskOperator, operator]
    using combined

open scoped Classical in
/-- The real parallel outcome correction applies its independent full-bank native mask and
retains every complete classical record, external correlation, and subnormalized block. -/
public lemma outcomeCorrection_execute_nativeMask
    {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (output : Fin width → CWriteRef ctx (.finite 2))
    (distinct : Function.Injective (fun index => (output index).key))
    (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (outcomeCorrection target output distinct oracles operations services).execute
        environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (target.nativeMaskOperator environment.quantum
          (fun index => decide ((entry.1.read (.storage (output index).toCStorageRef)).toFin = 1)))
        (1 : UnitaryOperator Reference)).mapClassical fun entry =>
          (entry.1, (entry.2.1,
            (entry.2.2, outcomeSelectedPath target output distinct oracles operations
              services entry.1))) := by
  simpa only [outcomeSelectedOperator_eq_nativeMaskOperator] using
    outcomeCorrection_execute_selected target output distinct oracles operations services
      environment Reference state

end

end QuantumAlg.Gate.ClassicalMask
