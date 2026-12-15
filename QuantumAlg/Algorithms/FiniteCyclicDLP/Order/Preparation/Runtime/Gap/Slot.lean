/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Selector
import all QuantumAlg.Core.Execution.Context.Embedding.References
import all QuantumAlg.Core.Execution.Context.Embedding.Selection
import all QuantumAlg.Core.Execution.Context.Union.Basis
import all QuantumAlg.Core.Execution.Context.Union.References
import all QuantumAlg.Core.Execution.Context.Union.Store.Laws
import all QuantumAlg.Core.Execution.Context.OwnedLayoutView.Placement

/-! # A paid fixed slot implementing the original physical gap stage -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}

/-- The two child registers and the actual placed references for an open rotation. -/
structure OpenRotationPlacement (control target : Fin ctx.systemCount)
    (one : CInputRef ctx (.unsignedWord 1))
    (denominator : CInputRef ctx (.unsignedWord width)) where
  sliced : RuntimeCtx .quantum
  view : OwnedLayoutView ctx sliced
  controlCtx : RuntimeCtx .quantum
  targetCtx : RuntimeCtx .quantum
  separate : RuntimeCtx.StorageDisjoint controlCtx targetCtx
  placement : ContextEmbedding (controlCtx.disjointUnion targetCtx separate) sliced
  controlWire : Fin controlCtx.systemCount
  targetWire : Fin targetCtx.systemCount
  controlQubit : (controlCtx.quantumLayout.wire controlWire).dimension = 2
  targetQubit : (targetCtx.quantumLayout.wire targetWire).dimension = 2
  controlPosition : view.sourcePosition (placement.position
    (ContextUnion.leftPosition controlCtx targetCtx separate controlWire)) = control
  targetPosition : view.sourcePosition (placement.position
    (ContextUnion.rightPosition controlCtx targetCtx separate targetWire)) = target
  localOne : CInputRef targetCtx (.unsignedWord 1)
  localDenominator : CInputRef targetCtx (.unsignedWord width)
  onePlacement : ∀ store, (view.store store).read
    (placement.input (ContextUnion.inputRight separate localOne)) = store.read one
  denominatorPlacement : ∀ store, (view.store store).read
    (placement.input (ContextUnion.inputRight separate localDenominator)) = store.read denominator

/-- The two half rotations see exactly the same paid words as the caller's full rotation. -/
lemma OpenRotationPlacement.reads {control target : Fin ctx.systemCount}
    {one : CInputRef ctx (.unsignedWord 1)} {denominator : CInputRef ctx (.unsignedWord width)}
    (physical : OpenRotationPlacement control target one denominator) (store : Store ctx) :
    let joined := (physical.placement.store (physical.view.store store)).1
    let targetStore := (ContextUnion.split physical.separate joined).2
    targetStore.read physical.localOne = store.read one ∧
      targetStore.read physical.localDenominator = store.read denominator := by
  let entry := physical.placement.store (physical.view.store store)
  let pieces := ContextUnion.split physical.separate entry.1
  have reads {shape : CShape} (input : CInputRef physical.targetCtx shape) :
      pieces.2.read input =
        (physical.view.store store).read
          (physical.placement.input (ContextUnion.inputRight physical.separate input)) :=
    calc
      pieces.2.read input = entry.1.read (ContextUnion.inputRight physical.separate input) := by
        have read := ContextUnion.contextUnion_read_join_right physical.separate
          pieces.1 pieces.2 input
        change (ContextUnion.join physical.separate
          (ContextUnion.split physical.separate entry.1).1
          (ContextUnion.split physical.separate entry.1).2).read _ = _ at read
        rw [ContextUnion.join_split_store] at read
        exact read.symm
      _ = (physical.view.store store).read (physical.placement.input
            (ContextUnion.inputRight physical.separate input)) := by
        have read := physical.placement.contextEmbedding_input_read entry.1 entry.2
          (ContextUnion.inputRight physical.separate input)
        change ((physical.placement.store).symm entry).read _ = _ at read
        dsimp only [entry] at read
        rw [Equiv.symm_apply_apply] at read
        exact read.symm
  exact ⟨(reads physical.localOne).trans (physical.onePlacement store),
    (reads physical.localDenominator).trans (physical.denominatorPlacement store)⟩

/-- Place the original parallel X and half rotation without changing its wire or operands. -/
def placedOpenRotation {control target : Fin ctx.systemCount}
    {one : CInputRef ctx (.unsignedWord 1)} {denominator : CInputRef ctx (.unsignedWord width)}
    (physical : OpenRotationPlacement control target one denominator) :
    Circuit (.quantum (AlgorithmGate.Ratio.model 1 width) oracles BitWord.model) ctx ctx false :=
  .ownedLayoutView physical.view (.embed physical.placement
    (openRotation physical.separate physical.localOne physical.localDenominator
      physical.controlWire physical.targetWire physical.controlQubit physical.targetQubit))

variable (scratch : SlotScratch ctx width)
    (order zero one : CInputRef ctx (.unsignedWord (width + 1)))
    (suffix : Fin (width + 1) → CWriteRef ctx (.unsignedWord (width + 1)))
    (oneBit : CInputRef ctx (.unsignedWord 1))
    (position : Fin (width + 1) ↪ Fin ctx.systemCount)
    (qubit : ∀ index, (ctx.quantumLayout.wire (position index)).dimension = 2)

/-- All choices are made by paid native bits in this slot's complete actual Store. -/
def paidSlot (lower upper : Fin (width + 1)) (ordered : lower < upper)
    (physical : OpenRotationPlacement (position lower) (position upper)
      oneBit (readWord (suffix lower))) (allowAllocation : Bool := true) :
    Circuit (.quantum (AlgorithmGate.Ratio.model 1 (width + 1)) oracles BitWord.model)
      ctx ctx allowAllocation :=
  (slotSelector scratch order zero one suffix oneBit lower upper ordered allowAllocation).seq
    (.embed (ContextEmbedding.identity ctx)
      (gapCode (gapChoice scratch.gap) (firstChoice scratch)
        (rotation oneBit (readWord (suffix lower)) 0 (position upper) (qubit upper))
        (placedOpenRotation physical) (gapHadamards position qubit lower upper ordered)))

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
