/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.Pivot
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Classical.Cost
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.SelectedOperators
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity
import all QuantumAlg.Core.Execution.Classical.Composition.Unitary

/-! # The original lookup's span-one propagation after the native pivot -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.StructuralAdjacent

open Execution

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {addressWidth wordWidth : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  (source : CInputRef ctx (.fixedVector (2 ^ (addressWidth + 1)) (.unsignedWord wordWidth)))
  {frame : SelectorFrame encoding addressWidth} (target : LookupTarget frame wordWidth)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (top : Bool) (address : Fin (2 ^ addressWidth))

private abbrev Model :=
  ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model services

private abbrev Fixed := Circuit (Model (oracles := oracles) (services := services)) ctx ctx false

private abbrev positions (count : Nat) : List (Fin count) := List.ofFn id

private def later (first : Fin wordWidth) : List (Fin wordWidth) :=
  (positions wordWidth).filter fun next => decide (first < next)

private def pair (first second : Fin wordWidth) :
    UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout :=
  if apart : first ≠ second then
    unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
      ((GateSpec.cnot (target.word.bit first) (target.word.bit second)
        (fun same => apart (target.distinct same))).program physical oracles)
  else UnitaryCircuit.identity _ _ _

private abbrev skip : Fixed (ctx := ctx) (oracles := oracles) (services := services) :=
  .unitary (UnitaryCircuit.identity _ _ _)

private abbrev chosen (first second : Fin wordWidth) :
    Fixed (ctx := ctx) (oracles := oracles) (services := services) :=
  .unitary (pair target physical sameWires first second)

private def following (first : Fin wordWidth) :
    Fixed (ctx := ctx) (oracles := oracles) (services := services) :=
  MaskSelection.code (StructuralPivot.flags source top address)
    (chosen target physical sameWires first) skip (later first)

/-- Only the first two active entries of the original row can contribute a span-one CNOT. -/
def code : Fixed (ctx := ctx) (oracles := oracles) (services := services) :=
  MaskSelection.code (StructuralPivot.flags source top address)
    (following source target physical sameWires top address) skip (positions wordWidth)

private def followingRecord (first : Fin wordWidth) (store : Store ctx) :
    Store ctx × (following (oracles := oracles) (services := services)
      source target physical sameWires top address first).Path :=
  MaskSelection.record (StructuralPivot.flags source top address)
    (chosen target physical sameWires first) skip
    (fun second entry => (entry, MaskPair.unitPath (pair target physical sameWires first second)))
    (fun entry => (entry, MaskPair.unitPath (UnitaryCircuit.identity _ _ _))) (later first) store

def record (store : Store ctx) :
    Store ctx × (code (oracles := oracles) (services := services)
      source target physical sameWires top address).Path :=
  MaskSelection.record (StructuralPivot.flags source top address)
    (following source target physical sameWires top address) skip
    (followingRecord source target physical sameWires top address)
    (fun entry => (entry, MaskPair.unitPath (UnitaryCircuit.identity _ _ _)))
    (positions wordWidth) store

private def followingOperator (environment : oracles.Interpretation) (first : Fin wordWidth)
    (store : Store ctx) : UnitaryOperator ctx.register :=
  MaskSelection.operator (StructuralPivot.flags source top address)
    (fun second _ => (pair target physical sameWires first second).matrix environment)
    (fun _ => MaskPair.identityOperator oracles environment) store (later first)

def operator (environment : oracles.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  MaskSelection.operator (StructuralPivot.flags source top address)
    (followingOperator source target physical sameWires top address environment)
    (fun _ => MaskPair.identityOperator oracles environment) store (positions wordWidth)

/-- The runtime arm has exactly the original literal mask's ordered active indices. -/
lemma active_positions (store : Store ctx) :
    (positions wordWidth).filter (fun bit =>
      (store.read (StructuralPivot.flags source top address bit)).toBool) =
      Word.constantOneIndices (tableValue (store.read source) top address) := by
  unfold Word.constantOneIndices
  apply congrArg (fun test : Fin wordWidth → Bool => (positions wordWidth).filter test)
  funext bit
  rw [tableValue_read]
  exact (RuntimeParity.wordBit_read (.vectorGet source (index top address)) bit store).trans
    (by
      cases store.read (.vectorGet source (index top address)) with
      | unsignedWord _ => rfl)

private lemma later_head (first : Fin wordWidth) (rest : List (Fin wordWidth))
    (ordered : (first :: rest).Pairwise (· < ·)) :
    ((first :: rest).filter (fun next => decide (first < next))).head? = rest.head? := by
  have keep : rest.filter (fun next => decide (first < next)) = rest := by
    apply List.filter_eq_self.mpr
    intro next member
    exact decide_eq_true ((List.pairwise_cons.mp ordered).1 next member)
  have exclude : decide (first < first) = false := decide_eq_false (lt_irrefl _)
  rw [List.filter_cons, exclude]
  change (rest.filter (fun next => decide (first < next))).head? = rest.head?
  exact congrArg List.head? keep

/-- Both native wire endpoints are the first two entries in the original compressed mask. -/
lemma operator_eq_rank_one (environment : oracles.Interpretation) (store : Store ctx) :
    operator source target physical sameWires top address environment store =
      match Word.constantOneIndices (tableValue (store.read source) top address) with
      | first :: second :: _ => (pair target physical sameWires first second).matrix environment
      | _ => MaskPair.identityOperator oracles environment := by
  let active := Word.constantOneIndices (tableValue (store.read source) top address)
  let enabled := fun bit => (store.read (StructuralPivot.flags source top address bit)).toBool
  have positions_eq : (positions wordWidth).filter enabled = active :=
    active_positions source top address store
  have ascending : active.Pairwise (· < ·) := by
    rw [← positions_eq]
    have allOrdered : (positions wordWidth).Pairwise (· < ·) := by
      apply List.pairwise_ofFn.mpr
      intro first second ordered
      exact ordered
    exact allOrdered.filter enabled
  have next_eq (first : Fin wordWidth) :
      (later first).find? enabled =
        (active.filter (fun next => decide (first < next))).head? := by
    rw [← List.head?_filter, ← positions_eq]
    unfold later
    simp only [List.filter_filter, Bool.and_comm]
  unfold operator
  rw [MaskSelection.operator_eq_find, ← List.head?_filter]
  change (match ((positions wordWidth).filter enabled).head? with
    | none => MaskPair.identityOperator oracles environment
    | some first => followingOperator source target physical sameWires top address
      environment first store) = _
  rw [positions_eq]
  change _ = (match active with
    | first :: second :: _ => (pair target physical sameWires first second).matrix environment
    | _ => MaskPair.identityOperator oracles environment)
  cases found : active with
  | nil => rfl
  | cons first rest =>
      change followingOperator source target physical sameWires top address environment
        first store = _
      unfold followingOperator
      rw [MaskSelection.operator_eq_find]
      change (match (later first).find? enabled with
        | none => MaskPair.identityOperator oracles environment
        | some second => (pair target physical sameWires first second).matrix environment) = _
      have ordered : (first :: rest).Pairwise (· < ·) := found ▸ ascending
      have picked : (later first).find? enabled =
          ((first :: rest).filter (fun next => decide (first < next))).head? :=
        (next_eq first).trans (congrArg (fun entries : List (Fin wordWidth) =>
          (entries.filter (fun next => decide (first < next))).head?) found)
      rw [picked, later_head first rest ordered]
      cases rest <;> rfl

lemma record_store (store : Store ctx) :
    (record (oracles := oracles) (services := services) source target physical sameWires
      top address store).1 = store := by
  unfold record
  apply MaskSelection.record_store
  · intro first entry
    unfold followingRecord
    exact MaskSelection.record_store _ _ _ _ _ (fun _ _ => rfl) (fun _ => rfl) _ _
  · intro entry
    rfl

lemma execute_record (environment : (Model (oracles := oracles) (services := services)).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (code source target physical sameWires top address)
      (record source target physical sameWires top address)
      (operator source target physical sameWires top address environment.quantum)
      environment Reference state := by
  have idle (Ref : Register) {Prior : Type} [Fintype Prior]
      (previous : State ctx Ref (services.HiddenState × Prior)) :
      Circuit.ExecutesStoreUnitaryRecord (skip (ctx := ctx))
        (fun store => (store, MaskPair.unitPath (UnitaryCircuit.identity _ _ _)))
        (fun _ => MaskPair.identityOperator oracles environment.quantum)
        environment Ref previous :=
    MaskPair.unitary_execute environment _ Ref previous
  have follow (first : Fin wordWidth) (Ref : Register) {Prior : Type} [Fintype Prior]
      (previous : State ctx Ref (services.HiddenState × Prior)) :
      Circuit.ExecutesStoreUnitaryRecord
        (following source target physical sameWires top address first)
        (followingRecord source target physical sameWires top address first)
        (followingOperator source target physical sameWires top address environment.quantum first)
        environment Ref previous := by
    exact MaskSelection.execute_record _ _ _ _ _ _ _ environment
      (fun _ next {_} _ body => MaskPair.unitary_execute environment _ next body)
      idle (later first) Ref previous
  exact MaskSelection.execute_record _ _ _ _ _ _ _ environment follow idle
    (positions wordWidth) Reference state

lemma quantumTime_le_one (path : (code (oracles := oracles) (services := services)
    source target physical sameWires top address).Path) :
    (code source target physical sameWires top address).quantumTime path ≤ 1 := by
  have idle (p : (skip (ctx := ctx) (oracles := oracles) (services := services)).Path) :
      (skip (ctx := ctx)).quantumTime p ≤ 1 := Nat.zero_le 1
  have edge (first second : Fin wordWidth)
      (p : (chosen (oracles := oracles) (services := services)
        target physical sameWires first second).Path) :
      (chosen target physical sameWires first second).quantumTime p ≤ 1 := by
    change DepthExpr.depthEval Resource.Event.quantumDuration
      ((pair target physical sameWires first second).eventDepth BitWord.model services) ≤ 1
    unfold pair
    split
    · rw [unitaryOfEqualWires_depth]
      exact Nat.le_refl 1
    · exact Nat.zero_le 1
  exact MaskSelection.quantumTime_le _ _ _ (positions wordWidth) 1
    (fun first => MaskSelection.quantumTime_le _ _ _ (later first) 1 (edge first) idle) idle path

lemma classicalWeight_zero (path : (code (oracles := oracles) (services := services)
    source target physical sameWires top address).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((code source target physical sameWires top address).resourcePool path) = 0 := by
  have idle (p : (skip (ctx := ctx) (oracles := oracles) (services := services)).Path) :
      classicalCost (skip (ctx := ctx)) p ≤ 0 :=
    (pureClassicalCost (UnitaryCircuit.identity _ _ _) p).le
  have edge (first second : Fin wordWidth)
      (p : (chosen (oracles := oracles) (services := services)
        target physical sameWires first second).Path) :
      classicalCost (chosen target physical sameWires first second) p ≤ 0 :=
    (pureClassicalCost (pair target physical sameWires first second) p).le
  apply Nat.eq_zero_of_le_zero
  exact MaskSelection.weighted_le _ _ _ (positions wordWidth)
    Resource.Event.classicalOperationWeight 0
    (fun first => MaskSelection.weighted_le _ _ _ (later first)
      Resource.Event.classicalOperationWeight 0 (edge first) idle) idle path

/-- Original center followed by its first native forward propagation layer. -/
def afterPivotCode : Fixed (ctx := ctx) (oracles := oracles) (services := services) :=
  (StructuralPivot.code source frame target physical sameWires top address).seq
    (code source target physical sameWires top address)

def afterPivotRecord (store : Store ctx) :
    Store ctx × (afterPivotCode (oracles := oracles) (services := services)
      source target physical sameWires top address).Path :=
  Circuit.sequenceStoreRecord
    (StructuralPivot.code source frame target physical sameWires top address)
    (code source target physical sameWires top address)
    (StructuralPivot.record source frame target physical sameWires top address)
    (record source target physical sameWires top address) store

lemma afterPivot_execute
    (environment : (Model (oracles := oracles) (services := services)).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (afterPivotCode source target physical sameWires top address)
      (afterPivotRecord source target physical sameWires top address)
      (fun store => operator source target physical sameWires top address environment.quantum
        (StructuralPivot.record (oracles := oracles) (services := services) source frame target
          physical sameWires top address store).1 *
        StructuralPivot.operator source frame target physical sameWires top address
          environment.quantum store)
      environment Reference state :=
  Circuit.execute_sequenceStoreUnitaryRecord
    (StructuralPivot.code source frame target physical sameWires top address)
    (code source target physical sameWires top address)
    (StructuralPivot.record source frame target physical sameWires top address)
    (record source target physical sameWires top address)
    (StructuralPivot.operator source frame target physical sameWires
      top address environment.quantum)
    (operator source target physical sameWires top address environment.quantum) environment
    (fun ref {_} _ previous =>
      StructuralPivot.execute_record source frame target physical sameWires top address
        environment ref previous)
    (fun ref {_} _ previous =>
      execute_record source target physical sameWires top address environment ref previous)
    Reference state

lemma afterPivotRecord_store (store : Store ctx) :
    (afterPivotRecord (oracles := oracles) (services := services)
      source target physical sameWires top address store).1 = store := by
  unfold afterPivotRecord
  rw [Circuit.sequenceStoreRecord_store, record_store, StructuralPivot.record_store]

lemma afterPivot_quantumTime_le_two
    (path : (afterPivotCode (oracles := oracles) (services := services)
      source target physical sameWires top address).Path) :
    (afterPivotCode source target physical sameWires top address).quantumTime path ≤ 2 := by
  rcases path with ⟨center, next⟩
  unfold afterPivotCode
  rw [Circuit.quantumTime_seq]
  exact Nat.add_le_add
    (StructuralPivot.quantumTime_le_one source frame target physical sameWires top address center)
    (quantumTime_le_one source target physical sameWires top address next)

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.StructuralAdjacent
