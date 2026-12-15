/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Slot
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.OpenRotation
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.OpenRotation.Record
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.OpenRotation.Source
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Denominator
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord
import all QuantumAlg.Core.Execution.Context.Embedding.Framing
import all QuantumAlg.Core.Execution.Context.Embedding.Unitary
import all QuantumAlg.Core.Execution.Context.Embedding.Union

/-! # The full placed open rotation reads and retains the actual slot Store -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

noncomputable section

open Execution

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    {control target : Fin ctx.systemCount}
    {one : CInputRef ctx (.unsignedWord 1)} {denominator : CInputRef ctx (.unsignedWord width)}
    (physical : OpenRotationPlacement control target one denominator)

private abbrev SlotModel (width : Nat) (oracles : OracleModel) :=
  ExecutionModel.quantum (AlgorithmGate.Ratio.model 1 width) oracles BitWord.model

private abbrev OpenRotationPlacement.localRecord (services : OracleModel) :=
  openRotationRecord (oracles := services) (operations := BitWord.model)
    physical.separate physical.localOne physical.localDenominator
    physical.controlWire physical.targetWire physical.controlQubit physical.targetQubit

private abbrev OpenRotationPlacement.localOperator (services : OracleModel) :=
  openRotationOperator (oracles := services) physical.separate physical.localOne
    physical.localDenominator physical.controlWire physical.targetWire
    physical.controlQubit physical.targetQubit

/-- The whole actual child path is recorded in the original caller Store. -/
def placedOpenRotationRecord (store : Store ctx) :
    Store ctx × (placedOpenRotation (oracles := oracles) physical).Path :=
  (store, (physical.localRecord oracles (physical.placement.store (physical.view.store store)).1).2)

/-- The original physical context frame retains the Store-selected native action. -/
def placedOpenRotationOperator (environment : oracles.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  physical.view.liftUnitary
    (physical.placement.liftUnitary (physical.localOperator oracles environment
      (physical.placement.store (physical.view.store store)).1))

/-- The actual slot placement keeps the entire caller Store and every reference coherence. -/
lemma placedOpenRotation_executeStoreUnitaryRecord
    (environment : (SlotModel width oracles).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (ClassicalOracleModel.empty.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (placedOpenRotation (oracles := oracles) physical)
      (placedOpenRotationRecord physical) (placedOpenRotationOperator physical environment.quantum)
      environment Reference state := by
  let body := openRotation (oracles := oracles) (operations := BitWord.model)
    physical.separate physical.localOne physical.localDenominator
    physical.controlWire physical.targetWire physical.controlQubit physical.targetQubit
  let record := physical.localRecord oracles
  let operator := physical.localOperator oracles
  let inner : Circuit (SlotModel width oracles) physical.sliced physical.sliced false :=
    .embed physical.placement body
  let scopedRecord (input : Store physical.sliced) : Store physical.sliced × inner.Path :=
    (input, (record (physical.placement.store input).1).2)
  let scopedOperator (input : Store physical.sliced) : UnitaryOperator physical.sliced.register :=
    physical.placement.liftUnitary (operator environment.quantum (physical.placement.store input).1)
  have child (Ref : Register) {H : Type} [Fintype H]
      (input : State physical.sliced Ref (ClassicalOracleModel.empty.HiddenState × H)) :
      Circuit.ExecutesStoreUnitaryRecord inner scopedRecord scopedOperator
        environment Ref input := by
    have actual := physical.placement.storeUnitary_record_execute (allocation := false)
      body record (operator environment.quantum) environment
      (openRotation_executeStoreUnitaryRecord physical.separate physical.localOne
        physical.localDenominator physical.controlWire physical.targetWire physical.controlQubit
        physical.targetQubit environment) Ref input
    have storeEq (current : Store _) : (record current).1 = current := rfl
    have restored (current : Store physical.sliced) :
        physical.placement.store.symm ((record (physical.placement.store current).1).1,
          (physical.placement.store current).2) = current := by
      rw [storeEq]
      exact physical.placement.store.symm_apply_apply current
    unfold Circuit.ExecutesStoreUnitaryRecord inner scopedRecord scopedOperator
    refine actual.trans ?_
    apply ExecutionState.executionState_mapClassical_congr
    funext entry
    dsimp only
    rw [restored entry.1]
  have actual := physical.view.storeUnitary_record_execute (allowAllocation := false)
    inner scopedRecord scopedOperator environment child Reference state
  unfold Circuit.ExecutesStoreUnitaryRecord placedOpenRotationRecord placedOpenRotationOperator
    placedOpenRotation
  refine actual.trans ?_
  apply ExecutionState.executionState_mapClassical_congr
  funext entry
  dsimp only [scopedRecord]
  rw [physical.view.store.symm_apply_apply]

/-- Both paths of the embedded paid rotation retain exactly the caller's angle operands. -/
lemma placedOpenRotation_pathOperands (store : Store ctx) :
    let entry := physical.placement.store (physical.view.store store)
    let path := (physical.localRecord oracles entry.1).2
    path.1.2 = path.2.2.1 ∧ path.1.2.1.val = (store.read one).toNat ∧
      path.1.2.2.val = (store.read denominator).toNat := by
  dsimp only
  let joined := (physical.placement.store (physical.view.store store)).1
  let rightPlacement := ContextEmbedding.alongUnionRight physical.controlCtx
    physical.targetCtx physical.separate
  have scope : (rightPlacement.store joined).1 =
      (ContextUnion.split physical.separate joined).2 := by
    dsimp only [rightPlacement]
    rw [ContextEmbedding.contextEmbedding_union_store_swap_value,
      ContextEmbedding.alongUnion_store]
    rfl
  have reads := physical.reads store
  refine ⟨openRotation_sameWords (oracles := oracles) (operations := BitWord.model)
    physical.separate physical.localOne physical.localDenominator physical.controlWire
    physical.targetWire physical.controlQubit physical.targetQubit joined, ?_, ?_⟩
  · change ((rightPlacement.store joined).1.read physical.localOne).toNat = _
    rw [scope]
    exact congrArg CShape.Value.toNat reads.1
  · change ((rightPlacement.store joined).1.read physical.localDenominator).toNat = _
    rw [scope]
    exact congrArg CShape.Value.toNat reads.2

/-- A legal paid operand selects the exact source angle in the real caller placement. -/
lemma placedOpenRotation_operator_eq_sourceAngle (environment : oracles.Interpretation)
    (store : Store ctx) {N : Nat} (expansion : OrderExpansion N) (gap : Fin expansion.gaps)
    (oneValue : (store.read one).toNat = 1)
    (divisor : (store.read denominator).toNat =
      OrderPreparation.Runtime.denominator expansion gap) :
    let pair := physical.controlCtx.disjointUnion physical.targetCtx physical.separate
    let site := joinedRotation physical.separate physical.localOne physical.localDenominator
      physical.controlWire physical.targetWire physical.controlQubit physical.targetQubit
    placedOpenRotationOperator physical environment store =
      physical.view.liftUnitary (physical.placement.liftUnitary
        ((originalOpenRotation pair.quantumLayout oracles site.left site.right
          site.different site.leftDim site.rightDim (sourceAngle expansion gap)).matrix
          environment)) := by
  intro pair site
  let joined := (physical.placement.store (physical.view.store store)).1
  let oneRef := ContextUnion.inputRight physical.separate physical.localOne
  let divisorRef := ContextUnion.inputRight physical.separate physical.localDenominator
  have values := placedOpenRotation_pathOperands (oracles := oracles) physical store
  have numeratorEq : (joined.read oneRef).toNat = (store.read one).toNat := by
    exact (congrArg (fun words : AlgorithmGate.Ratio.Words 1 width => words.1.val)
      values.1).symm.trans values.2.1
  have denominatorEq : (joined.read divisorRef).toNat = (store.read denominator).toNat := by
    exact (congrArg (fun words : AlgorithmGate.Ratio.Words 1 width => words.2.val)
      values.1).symm.trans values.2.2
  have angleEq : AlgorithmGate.Ratio.angle (joined.read oneRef).toNat
      (joined.read divisorRef).toNat = sourceAngle expansion gap := by
    rw [numeratorEq, denominatorEq, oneValue, divisor, sourceAngle_eq_integer_angle]
    simp only [AlgorithmGate.Ratio.angle, Nat.cast_one]
  unfold placedOpenRotationOperator OpenRotationPlacement.localOperator
  apply congrArg (physical.view.liftUnitary ∘ physical.placement.liftUnitary)
  rw [openRotationOperator_eq_sourceWord]
  change (originalOpenRotation pair.quantumLayout oracles site.left site.right site.different
    site.leftDim site.rightDim (AlgorithmGate.Ratio.angle (joined.read oneRef).toNat
      (joined.read divisorRef).toNat)).matrix environment = _
  rw [angleEq]

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
