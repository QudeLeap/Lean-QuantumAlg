/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Pair
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Parallel
import all QuantumAlg.Core.Execution.Circuit
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-! # Actual parallel CNOTs from separate stored intervals -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel

open Execution

noncomputable section

/-- A fixed interval owns its physical locations and reads only its local classical bit cells. -/
structure Interval (ctx : RuntimeCtx .quantum) where
  Data : Type
  encoding : BinaryLabelEncoding Data
  physical : QubitLayout encoding.width
  sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires
  leftWidth : Nat
  rightWidth : Nat
  left : Fin leftWidth → EncodedBit encoding
  right : Fin rightWidth → EncodedBit encoding
  apart : ∀ i j, (left i).wire ≠ (right j).wire
  first : Fin leftWidth → CInputRef ctx .bit
  second : Fin rightWidth → CInputRef ctx .bit

private abbrev Model (oracles : OracleModel) (services : ClassicalOracleModel) :=
  ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model services

private abbrev Body (ctx : RuntimeCtx .quantum) (oracles : OracleModel)
    (services : ClassicalOracleModel) :=
  Circuit (Model oracles services) ctx ctx false

/-- The whole layer uses only actual native disjoint parallel composition. -/
inductive Tree : RuntimeCtx .quantum → Type 1 where
  | empty (ctx : RuntimeCtx .quantum) : Tree ctx
  | interval {ctx : RuntimeCtx .quantum} (localInterval : Interval ctx) : Tree ctx
  | pair {left right : RuntimeCtx .quantum} (separate : RuntimeCtx.StorageDisjoint left right)
      (first : Tree left) (second : Tree right) : Tree (left.disjointUnion right separate)

namespace Tree

variable {oracles : OracleModel}

/-- Keep the genuine service state on the left and use empty grants to its right. -/
def code : {ctx : RuntimeCtx .quantum} → Tree ctx → (services : ClassicalOracleModel) →
    Body ctx oracles services
  | _, .empty _, _ => .unitary (UnitaryCircuit.identity _ _ _)
  | _, .interval node, _ => MaskPair.code node.physical node.sameWires node.left node.right
      node.apart node.first node.second
  | _, .pair separate first second, services =>
      .parallelQuantum (.rightEmpty services) separate (first.code services) (second.code .empty)

/-- The actual native time combines the interval times by maximum. -/
lemma quantumTime_le {ctx : RuntimeCtx .quantum} (tree : Tree ctx)
    (services : ClassicalOracleModel) (path : (tree.code (oracles := oracles) services).Path) :
    (tree.code services).quantumTime path ≤ 1 := by
  induction tree generalizing services with
  | empty ctx =>
      change 0 ≤ 1
      exact Nat.zero_le 1
  | interval node =>
      exact MaskPair.quantumTime_le node.physical node.sameWires node.left node.right
        node.apart node.first node.second path
  | @pair left right separate first second firstBound secondBound =>
      change (first.code services).Path × (second.code .empty).Path at path
      obtain ⟨firstPath, secondPath⟩ := path
      let combined := Circuit.parallelQuantum (allowAllocation := false) (.rightEmpty services)
        separate (first.code (oracles := oracles) services) (second.code .empty)
      let joinedPath : combined.Path := by
        change (first.code (oracles := oracles) services).Path × (second.code .empty).Path
        exact (firstPath, secondPath)
      change combined.quantumTime joinedPath ≤ 1
      have timing := Circuit.quantumTime_parallelQuantum (allowAllocation := false)
        (.rightEmpty services) separate (first.code (oracles := oracles) services)
        (second.code .empty) firstPath secondPath
      exact timing.trans_le (max_le (firstBound services firstPath) (secondBound .empty secondPath))

/-- The selected interval nodes retain their complete paths with no writes to these operands. -/
def path : {ctx : RuntimeCtx .quantum} → (tree : Tree ctx) →
    (services : ClassicalOracleModel) → Store ctx → (tree.code (oracles := oracles) services).Path
  | _, .empty _, _, _ => ()
  | _, .interval node, services, store =>
      (MaskPair.record (oracles := oracles) (services := services)
        node.physical node.sameWires node.left node.right node.apart
        node.first node.second store).2
  | _, @Tree.pair left right separate first second, services, store =>
      (first.path services ((ContextEmbedding.alongUnion left right separate).store store).1,
        second.path .empty ((ContextEmbedding.alongUnionRight left right separate).store store).1)

/-- The interpreted layer applies each locally selected unitary on its original wires. -/
def operator (environment : oracles.Interpretation) : {ctx : RuntimeCtx .quantum} →
    Tree ctx → Store ctx → UnitaryOperator ctx.register
  | _, .empty ctx, _ =>
      (UnitaryCircuit.identity AlgorithmGate.model oracles ctx.quantumLayout).matrix environment
  | _, .interval node, store =>
      MaskPair.operator node.physical node.sameWires node.left node.right node.apart
        node.first node.second environment store
  | _, @Tree.pair left right separate first second, store =>
      let front := ContextEmbedding.alongUnion left right separate
      let back := ContextEmbedding.alongUnionRight left right separate
      back.liftUnitary (second.operator environment (back.store store).1) *
        front.liftUnitary (first.operator environment (front.store store).1)

/-- Every original Store, history and arbitrary reference block sees that same physical layer. -/
lemma execute_record {ctx : RuntimeCtx .quantum} (tree : Tree ctx)
    (services : ClassicalOracleModel) (environment : (Model oracles services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (tree.code services)
      (fun store => (store, tree.path services store)) (tree.operator environment.quantum)
      environment Reference state := by
  induction tree generalizing services Reference History with
  | empty ctx =>
      unfold Circuit.ExecutesStoreUnitaryRecord
      refine (Circuit.execute_unitary (allowAllocation := false) environment state
        (.identity _ _ _)).trans ?_
      exact ExecutionState.executionState_mapClassical_congr _ rfl
  | interval node =>
      exact MaskPair.execute_unchanged node.physical node.sameWires node.left node.right node.apart
        node.first node.second environment Reference state
  | @pair left right separate first second firstLaw secondLaw =>
      exact Circuit.execute_parallelStoreUnitaryRecord (.rightEmpty services) separate
        (first.code services) (second.code .empty) (first.path services) (second.path .empty)
        (first.operator environment.quantum) (second.operator environment.quantum) environment
        (fun ref {_} _ prior => firstLaw services _ ref prior)
        (fun ref {_} _ prior => secondLaw .empty _ ref prior) Reference state

end Tree

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel
