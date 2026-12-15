/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Schedule
import all QuantumAlg.Core.Execution.Circuit
import all QuantumAlg.Core.Execution.Classical.Composition.Unitary
import all QuantumAlg.Core.Execution.Classical.Pushforward
import Lean.Elab.Tactic.Omega

/-! # Fixed forward or reverse traversals of the original physical mask layers -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel

open Gate.ClassicalMask (Leaf)
open Execution

noncomputable section

private abbrev Model (oracles : OracleModel) (services : ClassicalOracleModel) :=
  ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model services

/-- The actual caller entries partition into the currently resident interval scopes. -/
structure Layout (ctx : RuntimeCtx .quantum) where
  intervals : List (List Leaf)
  bits : BitLeaves intervals
  keys : ((orderedEntries intervals).map RuntimeEntry.key).Nodup
  identities : (Identities (orderedEntries intervals)).Nodup
  present : orderedEntries intervals ⊆ ctx.entries

private def Layout.descend {ctx : RuntimeCtx .quantum} (layout : Layout ctx) (width : Nat) :
    Layout ctx where
  intervals := MaskParallel.descend width layout.intervals
  bits := descend_bitLeaves width layout.intervals layout.bits
  keys := by rw [descend_entries]; exact layout.keys
  identities := by rw [descend_entries]; exact layout.identities
  present := by rw [descend_entries]; exact layout.present

private structure ParallelLayer (ctx : RuntimeCtx .quantum) (oracles : OracleModel)
    (services : ClassicalOracleModel) where
  code : Circuit (Model oracles services) ctx ctx false
  time : ∀ path, code.quantumTime path ≤ 1
  path : Store ctx → code.Path
  operator : oracles.Interpretation → Store ctx → UnitaryOperator ctx.register
  executes : ∀ (environment : (Model oracles services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)),
      Circuit.ExecutesStoreUnitaryRecord code (fun store => (store, path store))
        (operator environment.quantum) environment Reference state

variable {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}

private def placedLayer (groups : List IntervalGroup)
    (unique : ((selectedEntries groups).map RuntimeEntry.key).Nodup)
    (present : selectedEntries groups ⊆ ctx.entries) : ParallelLayer ctx oracles services where
  code := layerCode groups unique present
  time := layerCode_quantumTime groups unique present
  path := layerPath groups unique present
  operator := layerOperator groups unique present
  executes := layerCode_execute groups unique present

private def Layout.layer (layout : Layout ctx) (width : Nat) (transpose : Bool) :
    ParallelLayer ctx oracles services :=
  let groups := grouped width layout.intervals layout.bits layout.keys layout.identities
  let unique : ((selectedEntries groups).map RuntimeEntry.key).Nodup := by
    rw [grouped_entries]
    exact layout.keys
  let present : selectedEntries groups ⊆ ctx.entries := by
    rw [grouped_entries]
    exact layout.present
  if transpose then
    placedLayer (groups.map IntervalGroup.transpose)
      (((groups_transpose_entries groups).map RuntimeEntry.key).nodup_iff.mpr unique)
      (fun _ member => present ((groups_transpose_entries groups).mem_iff.mp member))
  else
    placedLayer groups unique present

private def Layout.layers (transpose : Bool) :
    Nat → Layout ctx → List (ParallelLayer ctx oracles services)
  | 0, _ => []
  | height + 1, layout =>
      layout.layer (2 ^ height) transpose :: Layout.layers transpose height
        (layout.descend (2 ^ height))

private lemma Layout.layers_length (transpose : Bool) (height : Nat) (layout : Layout ctx) :
    (layout.layers (oracles := oracles) (services := services) transpose height).length =
      height := by
  induction height generalizing layout with
  | zero => rfl
  | succ height ih =>
      change _ + 1 = height + 1
      exact congrArg (· + 1) (ih (layout.descend (2 ^ height)))

private def sequence : List (ParallelLayer ctx oracles services) →
    Circuit (Model oracles services) ctx ctx false
  | [] => MaskPair.skip (ctx := ctx)
  | layer :: tail => layer.code.seq (sequence tail)

private lemma sequence_quantumTime (layers : List (ParallelLayer ctx oracles services))
    (path : (sequence layers).Path) :
    (sequence layers).quantumTime path ≤ layers.length := by
  induction layers with
  | nil =>
      change 0 ≤ 0
      exact le_rfl
  | cons layer rest ih =>
      change layer.code.Path × (sequence rest).Path at path
      obtain ⟨first, tail⟩ := path
      have time := Circuit.quantumTime_seq layer.code (sequence rest) first tail
      have bound := Nat.add_le_add (layer.time first) (ih tail)
      exact time.trans_le (by simpa only [List.length_cons, Nat.add_comm] using bound)

private def sequencePath : (layers : List (ParallelLayer ctx oracles services)) → Store ctx →
    (sequence layers).Path
  | [], _ =>
      MaskPair.unitPath (UnitaryCircuit.identity AlgorithmGate.model oracles ctx.quantumLayout)
  | layer :: rest, store => by
      change layer.code.Path × (sequence rest).Path
      exact (layer.path store, sequencePath rest store)

private def sequenceOperator (environment : oracles.Interpretation)
    (store : Store ctx) : List (ParallelLayer ctx oracles services) → UnitaryOperator ctx.register
  | [] => MaskPair.identityOperator (ctx := ctx) oracles environment
  | layer :: rest => sequenceOperator environment store rest * layer.operator environment store

private lemma sequence_execute (layers : List (ParallelLayer ctx oracles services))
    (environment : (Model oracles services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (sequence layers)
      (fun store => (store, sequencePath layers store))
      (fun store => sequenceOperator environment.quantum store layers)
      environment Reference state := by
  induction layers generalizing Reference History with
  | nil => exact MaskPair.unitary_execute environment _ Reference state
  | cons layer rest ih =>
      have execution := Circuit.execute_sequenceStoreUnitaryRecord layer.code (sequence rest)
        (fun store => (store, layer.path store)) (fun store => (store, sequencePath rest store))
        (layer.operator environment.quantum)
        (fun store => sequenceOperator environment.quantum store rest) environment
        (fun ref {_} _ prior => layer.executes environment ref prior)
        (fun ref {_} _ prior => ih ref prior) Reference state
      unfold Circuit.ExecutesStoreUnitaryRecord
      refine execution.trans ?_
      exact ExecutionState.executionState_mapClassical_congr _ rfl

private def orderedLayers (layout : Layout ctx) (height : Nat) (reverseOrder transpose : Bool) :
    List (ParallelLayer ctx oracles services) :=
  let layers := layout.layers transpose height
  if reverseOrder then layers.reverse else layers

/-- Build one fixed physical traversal. Order and direction are syntax parameters. -/
def pass (layout : Layout ctx) (height : Nat) (reverseOrder transpose : Bool) :
    Circuit (Model oracles services) ctx ctx false :=
  sequence (orderedLayers layout height reverseOrder transpose)

/-- The complete pass takes at most one native quantum step per actual layer. -/
lemma pass_quantumTime (layout : Layout ctx) (height : Nat) (reverseOrder transpose : Bool)
    (path : (pass (oracles := oracles) (services := services)
      layout height reverseOrder transpose).Path) :
    (pass layout height reverseOrder transpose).quantumTime path ≤ height := by
  unfold pass at path ⊢
  refine (sequence_quantumTime _ path).trans (Nat.le_of_eq ?_)
  cases reverseOrder <;> simp [orderedLayers, Layout.layers_length]

/-- The selected path records each original interval's actual branch choices. -/
def passPath (layout : Layout ctx) (height : Nat) (reverseOrder transpose : Bool)
    (store : Store ctx) :
    (pass (oracles := oracles) (services := services) layout height reverseOrder transpose).Path :=
  sequencePath (orderedLayers layout height reverseOrder transpose) store

/-- The selected pass composes its original physical operators in the actual layer order. -/
def passOperator (layout : Layout ctx) (height : Nat) (reverseOrder transpose : Bool)
    (environment : oracles.Interpretation) (store : Store ctx) : UnitaryOperator ctx.register :=
  sequenceOperator (services := services) environment store
    (orderedLayers layout height reverseOrder transpose)

/-- The original classical operands are stable throughout the complete physical pass. -/
lemma pass_execute (layout : Layout ctx) (height : Nat) (reverseOrder transpose : Bool)
    (environment : (Model oracles services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (pass layout height reverseOrder transpose)
      (fun store => (store, passPath layout height reverseOrder transpose store))
      (passOperator (services := services) layout height reverseOrder transpose
        environment.quantum) environment Reference state :=
  sequence_execute (orderedLayers layout height reverseOrder transpose)
    environment Reference state

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel
