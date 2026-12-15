/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Teleportation.Parallel.Feedback.Program
import all QuantumAlg.Core.Execution.Classical.Composition.Unitary

/-!
# Complete selected execution of the two actual parallel correction banks

The original Store selects both fixed native banks. X executes before Z on
Bob; neither bank changes the Store. The actual two full paths are retained
beside the original hidden state and history. The exact grouping transports
the complete density operator with its arbitrary quantum reference, without
discarding coherence, conditioning away outcomes or renormalizing any block.
-/

namespace QuantumAlg.QuantumTeleportation.Parallel.Feedback

open Execution Gate.ClassicalMask

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

/-- The product of the actual selected Z and X bank matrices on their complete grouped frame. -/
def bodyOperator (count : Nat) {oracles : OracleModel} (environment : oracles.Interpretation)
    (store : Store (context count)) : UnitaryOperator (context count).register :=
  Tree.nativeSelectedOperator Gate.ZOp environment (tree count 0) store *
    Tree.nativeSelectedOperator Gate.XOp environment (tree count 1) store

/-- Both complete selected paths, in their actual chronological order. -/
def bodyPath (count : Nat) (oracles : OracleModel) (operations : ClassicalOpModel)
    (services : ClassicalOracleModel) (store : Store (context count)) :
    (body count oracles operations services).Path :=
  (Tree.nativeSelectedPath Gate.XOp oracles operations (tree count 1) services store,
    Tree.nativeSelectedPath Gate.ZOp oracles operations (tree count 0) services store)

/-- The two existing bank execution laws compose on the same actual intermediate Store. -/
lemma body_execute_selected (count : Nat)
    {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State (context count) Reference (services.HiddenState × History)) :
    (body count oracles operations services).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (bodyOperator count environment.quantum entry.1)
        (1 : UnitaryOperator Reference)).mapClassical
          (fun entry => (entry.1, (entry.2.1, (entry.2.2,
            bodyPath count oracles operations services entry.1)))) := by
  let first := (tree count 1).nativeCode Gate.XOp oracles operations services
  let second := (tree count 0).nativeCode Gate.ZOp oracles operations services
  let firstPath := Tree.nativeSelectedPath Gate.XOp oracles operations (tree count 1) services
  let secondPath := Tree.nativeSelectedPath Gate.ZOp oracles operations (tree count 0) services
  have firstEquation (Ref : Register) {Past : Type} [Fintype Past]
      (initial : State (context count) Ref (services.HiddenState × Past)) :
      first.execute environment Ref initial =
        (initial.applyUnitary fun entry => UnitaryOperator.prodTensor
          (Tree.nativeSelectedOperator Gate.XOp environment.quantum (tree count 1) entry.1)
          (1 : UnitaryOperator Ref)).mapClassical
            (fun entry => (entry.1, (entry.2.1, (entry.2.2, firstPath entry.1)))) :=
    ((tree count 1).nativeTree_execute_selected Gate.XOp services environment Ref initial).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)
  have secondEquation (Ref : Register) {Past : Type} [Fintype Past]
      (initial : State (context count) Ref (services.HiddenState × Past)) :
      second.execute environment Ref initial =
        (initial.applyUnitary fun entry => UnitaryOperator.prodTensor
          (Tree.nativeSelectedOperator Gate.ZOp environment.quantum (tree count 0) entry.1)
          (1 : UnitaryOperator Ref)).mapClassical
            (fun entry => (entry.1, (entry.2.1, (entry.2.2, secondPath entry.1)))) :=
    ((tree count 0).nativeTree_execute_selected Gate.ZOp services environment Ref initial).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)
  exact (Circuit.execute_sequenceStoreUnitaryRecord first second
    (fun store => (store, firstPath store)) (fun store => (store, secondPath store))
    (Tree.nativeSelectedOperator Gate.XOp environment.quantum (tree count 1))
    (Tree.nativeSelectedOperator Gate.ZOp environment.quantum (tree count 0))
    environment firstEquation secondEquation Reference state).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)

/-- The complete physical coordinate equality comes from the actual ordered wire-role view. -/
def physicalBasis (count : Nat) :
    (Parallel.context count).register.Index ≃ (context count).register.Index :=
  Equiv.cast (congrArg Register.Index (view count).register_eq)

/-- Observe the same actual selected matrices back on the original physical frame. -/
def selectedOperator (count : Nat) {oracles : OracleModel}
    (environment : oracles.Interpretation) (original : Store (Parallel.context count)) :
    UnitaryOperator (Parallel.context count).register :=
  UnitaryOperator.reindex (physicalBasis count).symm
    (bodyOperator count environment ((view count).store original))

/-- The original Store selects and retains both complete real native paths. -/
def selectedPath (count : Nat) (oracles : OracleModel) (operations : ClassicalOpModel)
    (services : ClassicalOracleModel) (original : Store (Parallel.context count)) :
    (code count oracles operations services).Path :=
  bodyPath count oracles operations services ((view count).store original)

private lemma physical_reference (count : Nat) (operator : UnitaryOperator (context count).register)
    (Reference : Register) :
    UnitaryOperator.reindex ((view count).referenceBasis Reference).symm
        (UnitaryOperator.prodTensor operator (1 : UnitaryOperator Reference)) =
      UnitaryOperator.prodTensor (UnitaryOperator.reindex (physicalBasis count).symm operator)
        (1 : UnitaryOperator Reference) := by
  apply Subtype.ext
  funext row column
  rfl

/-- The actual original-context execution keeps every complete classical-quantum-reference block. -/
lemma code_execute_selected (count : Nat)
    {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State (Parallel.context count) Reference (services.HiddenState × History)) :
    (code count oracles operations services).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (selectedOperator count environment.quantum entry.1)
        (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
          (entry.1, (entry.2.1, (entry.2.2,
          selectedPath count oracles operations services entry.1)))) := by
  rw [code_execute, body_execute_selected]
  unfold QuantumLayoutView.join QuantumLayoutView.split
  simp only [ExecutionState.executionState_mapClassical_comp]
  rw [Tree.coordinate_selected_record]
  apply Tree.selected_map_congr state
  · funext entry
    exact physical_reference count _ Reference
  · funext entry
    change ((view count).store.symm ((view count).store entry.1),
        (entry.2.1, (entry.2.2, selectedPath count oracles operations services entry.1))) = _
    rw [Equiv.symm_apply_apply]

end

end QuantumAlg.QuantumTeleportation.Parallel.Feedback
