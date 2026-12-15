/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Service
import all QuantumAlg.Core.Execution.Context.Embedding.Unitary.Placement
import all QuantumAlg.Core.Execution.Context.Embedding.Union
import all QuantumAlg.Core.Base.UnitaryCircuit.Placement.Composition
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Slot.Placement
import all QuantumAlg.Components.Gates.SingleQubit.Placement

/-! # Passing the original group service through an idle branch preserves the exact operator -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution UnitaryCircuit OrderPreparation.Runtime

noncomputable section

variable {ctx : RuntimeCtx .quantum}

private abbrev joinedCtx (ctx : RuntimeCtx .quantum) :=
  ctx.disjointUnion emptyCtx (separateEmpty ctx)

private def stayLeft (ctx : RuntimeCtx .quantum) : ContextEmbedding ctx (joinedCtx ctx) :=
  ContextEmbedding.alongUnion ctx emptyCtx (separateEmpty ctx)

private def stayRight (ctx : RuntimeCtx .quantum) : ContextEmbedding emptyCtx (joinedCtx ctx) :=
  ContextEmbedding.alongUnionRight ctx emptyCtx (separateEmpty ctx)

private lemma service_original_store (store : Store ctx) :
    ((stayLeft ctx).store ((removeEmpty ctx).store store).1).1 = store := by
  let first := removeEmpty ctx
  let second := stayLeft ctx
  apply Store.store_eq_of_storage_reads
  intro shape ref
  have expected : first.input (second.input (.storage ref)) = CInputRef.storage ref := by
    apply congrArg CInputRef.storage
    exact CStorageRef.storageRef_eq_of_key _ _ rfl
  rw [← second.split_local_read, ← first.split_local_read, expected]

private lemma service_original_ports :
    (stayLeft ctx).position.trans (removeEmpty ctx).position =
      Function.Embedding.refl (Fin ctx.systemCount) := by
  apply Function.Embedding.ext
  intro index
  apply ctx.quantumLayout.position_eq_of_identity_eq
  rw [Function.Embedding.trans_apply, (removeEmpty ctx).contextEmbedding_position_wire,
    (stayLeft ctx).contextEmbedding_position_wire]
  rfl

private lemma service_identity_operator (operator : UnitaryOperator ctx.register) :
    operatorAt ctx.quantumLayout ctx.quantumLayout (Function.Embedding.refl _) (fun _ => rfl)
      operator = operator := by
  apply Subtype.ext
  funext row column
  exact operatorAt_entry_of_surjective ctx.quantumLayout ctx.quantumLayout
    (Function.Embedding.refl _) (fun _ => rfl) (fun index => ⟨index, rfl⟩) operator row column

/-- The existing wrapper retains the exact selected child operator and physical order. -/
lemma keepServiceOperator_eq_child {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel}
    (child : Circuit (.quantum gates oracles operations) ctx ctx false)
    (record : Store ctx → Store ctx × child.Path)
    (operator : Store ctx → UnitaryOperator ctx.register) (store : Store ctx) :
    keepServiceOperator child record operator store = operator store := by
  let left := stayLeft ctx
  let right := stayRight ctx
  let outer := removeEmpty ctx
  let viewed := (outer.store store).1
  change outer.liftUnitary
    (right.liftUnitary 1 * left.liftUnitary (operator (left.store viewed).1)) = operator store
  have noGate : right.liftUnitary (1 : UnitaryOperator emptyCtx.register) = 1 := by
    rw [ContextEmbedding.liftUnitary_eq_operatorAt, operatorAt_one]
  have sameStore : (left.store viewed).1 = store := service_original_store store
  rw [noGate, one_mul, sameStore, ContextEmbedding.liftUnitary_eq_operatorAt,
    ContextEmbedding.liftUnitary_eq_operatorAt, operatorAt_compose]
  exact (operatorAt_congr_ports _ _ service_original_ports _ _ _).trans
    (service_identity_operator (operator store))

/-- The original service's idle arm preserves every actual write of its left child. -/
lemma keepServiceRecord_store {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} (services : ClassicalOracleModel)
    (child : Circuit (.quantum gates oracles operations) ctx ctx false)
    (record : Store ctx → Store ctx × child.Path) (store : Store ctx) :
    (keepServiceRecord services child record store).1 = (record store).1 := by
  let left := stayLeft ctx
  let right := stayRight ctx
  let outer := removeEmpty ctx
  let pieces := outer.store store
  let opened := left.store pieces.1
  have start : opened.1 = store := service_original_store store
  let selected := (record opened.1).1
  let after := left.store.symm (selected, opened.2)
  let rightPart := right.store after
  let returned := outer.store.symm (after, pieces.2)
  have idleSame : right.store.symm (rightPart.1, rightPart.2) = after :=
    right.store.symm_apply_apply after
  have final : (keepServiceRecord services child record store).1 = returned := by
    change outer.store.symm (right.store.symm (rightPart.1, rightPart.2), pieces.2) = _
    rw [idleSame]
  have handed := service_original_store returned
  change (left.store (outer.store returned).1).1 = returned at handed
  have openedAgain : (outer.store returned).1 = after :=
    congrArg Prod.fst (outer.store.apply_symm_apply (after, pieces.2))
  have wrote : (left.store after).1 = selected :=
    congrArg Prod.fst (left.store.apply_symm_apply (selected, opened.2))
  rw [openedAgain, wrote] at handed
  exact final.trans (handed.symm.trans (congrArg (fun current => (record current).1) start))

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
