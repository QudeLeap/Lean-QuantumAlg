/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Model.BitWord
import all QuantumAlg.Components.GateModel.Algorithm
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Parallel

/-! # Parallel physical groups selected by the original finite outcome cells -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution

noncomputable section

variable {oracles : OracleModel}

private abbrev Model (services : ClassicalOracleModel) :=
  ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model services

private abbrev Body (ctx : RuntimeCtx .quantum) (services : ClassicalOracleModel) :=
  Circuit (Model (oracles := oracles) services) ctx ctx false

/-- Each leaf stores a real finite outcome reference and its complete native unitary arm. -/
inductive ResultGroupTree (oracles : OracleModel) : RuntimeCtx .quantum → Type 1 where
  | frame (ctx : RuntimeCtx .quantum) : ResultGroupTree oracles ctx
  | group {ctx : RuntimeCtx .quantum} (input : CInputRef ctx (.finite 2))
      (arm : UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout)
      (within : arm.evaluatedEventDepth (fun _ => 1) ≤ 1) :
      ResultGroupTree oracles ctx
  | pair {left right : RuntimeCtx .quantum} (separate : RuntimeCtx.StorageDisjoint left right)
      (first : ResultGroupTree oracles left) (rest : ResultGroupTree oracles right) :
      ResultGroupTree oracles (left.disjointUnion right separate)

namespace ResultGroupTree

/-- The live service state remains on the first side of each parallel join. -/
def code : {ctx : RuntimeCtx .quantum} → ResultGroupTree oracles ctx →
    (services : ClassicalOracleModel) → Body (oracles := oracles) ctx services
  | _, .frame _, _ => .unitary (UnitaryCircuit.identity _ _ _)
  | _, .group input arm _, _ => resultCellGroupCorrection input arm
  | _, .pair separate first rest, services =>
      .parallelQuantum (.rightEmpty services) separate (first.code services) (rest.code .empty)

/-- The selected paths retain the original cells and use the actual Store reads. -/
def path : {ctx : RuntimeCtx .quantum} → (tree : ResultGroupTree oracles ctx) →
    (services : ClassicalOracleModel) → Store ctx → (tree.code services).Path
  | _, .frame _, _, _ => ()
  | _, .group input arm _, services, store =>
      (resultCellGroupRecord (operations := BitWord.model) (services := services)
        input arm store).2
  | _, @ResultGroupTree.pair _ left right separate first rest, services, store =>
      (first.path services ((ContextEmbedding.alongUnion left right separate).store store).1,
        rest.path .empty ((ContextEmbedding.alongUnionRight left right separate).store store).1)

/-- Each selected arm acts on its original part of the full live register. -/
def operator (environment : oracles.Interpretation) : {ctx : RuntimeCtx .quantum} →
    ResultGroupTree oracles ctx → Store ctx → UnitaryOperator ctx.register
  | _, .frame ctx, _ =>
      (UnitaryCircuit.identity AlgorithmGate.model oracles ctx.quantumLayout).matrix environment
  | _, .group input arm _, store =>
      (if decide ((store.read input).toFin = 1) then arm else groupIdle).matrix environment
  | _, @ResultGroupTree.pair _ left right separate first rest, store =>
      let front := ContextEmbedding.alongUnion left right separate
      let back := ContextEmbedding.alongUnionRight left right separate
      back.liftUnitary (rest.operator environment (back.store store).1) *
        front.liftUnitary (first.operator environment (front.store store).1)

/-- The actual layer preserves the entire Store and applies its selected operator with Reference. -/
lemma execute_record {ctx : RuntimeCtx .quantum} (tree : ResultGroupTree oracles ctx)
    (services : ClassicalOracleModel)
    (environment : (Model (oracles := oracles) services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (tree.code services)
      (fun store => (store, tree.path services store)) (tree.operator environment.quantum)
      environment Reference state := by
  induction tree generalizing services Reference History with
  | frame ctx =>
      unfold Circuit.ExecutesStoreUnitaryRecord
      refine (Circuit.execute_unitary (allowAllocation := false) environment state
        (.identity _ _ _)).trans ?_
      exact ExecutionState.executionState_mapClassical_congr _ rfl
  | group input arm _ =>
      exact resultCellGroupCorrection_execute input arm environment Reference state
  | @pair left right separate first rest firstLaw restLaw =>
      exact Circuit.execute_parallelStoreUnitaryRecord (.rightEmpty services) separate
        (first.code services) (rest.code .empty) (first.path services) (rest.path .empty)
        (first.operator environment.quantum) (rest.operator environment.quantum) environment
        (fun ref {_} _ prior => firstLaw services _ ref prior)
        (fun ref {_} _ prior => restLaw .empty _ ref prior) Reference state

/-- The complete physical correction occupies at most one quantum step. -/
lemma quantumTime_le {ctx : RuntimeCtx .quantum} (tree : ResultGroupTree oracles ctx)
    (services : ClassicalOracleModel) (selected : (tree.code services).Path) :
    (tree.code services).quantumTime selected ≤ 1 := by
  induction tree generalizing services with
  | frame ctx =>
      change 0 ≤ 1
      exact Nat.zero_le _
  | group input arm within =>
      exact resultCellGroupCorrection_quantumTime_le input arm 1 within selected
  | @pair left right separate first rest firstBound restBound =>
      change (first.code services).Path × (rest.code .empty).Path at selected
      obtain ⟨firstPath, restPath⟩ := selected
      exact (Circuit.quantumTime_parallelQuantum (.rightEmpty services) separate
        (first.code services) (rest.code .empty) firstPath restPath).trans_le
        (max_le (firstBound services firstPath) (restBound .empty restPath))

end ResultGroupTree

end

end QuantumAlg.EncodedBit.WindowLookup
