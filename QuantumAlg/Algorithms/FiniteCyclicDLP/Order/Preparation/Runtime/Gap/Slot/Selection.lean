/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Order
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Slot.Execution

/-! # Exact original action for the actual idle, first, and later gap arms -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

noncomputable section

open Execution

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    (scratch : SlotScratch ctx width)
    (order zero one : CInputRef ctx (.unsignedWord (width + 1)))
    (suffix : Fin (width + 1) → CWriteRef ctx (.unsignedWord (width + 1)))
    (oneBit : CInputRef ctx (.unsignedWord 1))
    (position : Fin (width + 1) ↪ Fin ctx.systemCount)
    (qubit : ∀ index, (ctx.quantumLayout.wire (position index)).dimension = 2)
    (lower upper : Fin (width + 1)) (ordered : lower < upper)
    (physical : OpenRotationPlacement (position lower) (position upper)
      oneBit (readWord (suffix lower)))
    (permission : Bool) (store : Store ctx)

/-- An inactive real selector executes no quantum action at this slot. -/
lemma paidSlot_idle (environment : oracles.Interpretation) :
    let next := (slotSelectorRecord (model := NativeModel width oracles) scratch order zero one
      suffix oneBit lower upper ordered store permission).1
    (next.read (gapChoice scratch.gap)).toBool = false →
    paidSlotOperator scratch order zero one suffix oneBit position qubit lower upper ordered
      physical environment store permission = 1 := by
  intro next inactive
  dsimp only [next] at inactive
  simp only [paidSlotOperator, inactive, Bool.false_eq_true, ↓reduceIte]

/-- The first real active slot selects one placed native full rotation with the paid divisor. -/
lemma paidSlot_first (environment : oracles.Interpretation) :
    let next := (slotSelectorRecord (model := NativeModel width oracles) scratch order zero one
      suffix oneBit lower upper ordered store permission).1
    (next.read (gapChoice scratch.gap)).toBool = true →
    (next.read (firstChoice scratch)).toBool = true →
    ∀ {N : Nat} (expansion : OrderExpansion N) (gap : Fin expansion.gaps),
    (next.read oneBit).toNat = 1 →
    (next.read (readWord (suffix lower))).toNat = denominator expansion gap →
    paidSlotOperator scratch order zero one suffix oneBit position qubit lower upper ordered
      physical environment store permission =
      (gapHadamards (oracles := oracles) position qubit lower upper ordered).matrix environment *
      (Gate.singleQubitAt ctx.quantumLayout oracles (rotYOp (sourceAngle expansion gap))
        (position upper) (qubit upper)).matrix environment := by
  intro next enabled first N expansion gap oneValue divisor
  dsimp only [next] at enabled first
  dsimp only [paidSlotOperator]
  rw [enabled, first]
  let word := gapHadamards (oracles := oracles) position qubit lower upper ordered
  simp only [↓reduceIte]
  unfold GateModel.Operands.localOperator
  rw [rotationApplication_operator]
  change word.matrix environment *
      (Gate.singleQubitApplication ctx.quantumLayout
        (rotYOp (AlgorithmGate.Ratio.angle (next.read oneBit).toNat
          (next.read (readWord (suffix lower))).toNat)) (position upper) (qubit upper)).operator =
    word.matrix environment * (Gate.singleQubitApplication ctx.quantumLayout
      (rotYOp (sourceAngle expansion gap)) (position upper) (qubit upper)).operator
  simp only [oneValue, divisor, sourceAngle_eq_integer_angle, AlgorithmGate.Ratio.angle,
    Nat.cast_one]

/-- A later real active slot reads the same divisor in its original open-control word. -/
lemma paidSlot_later (environment : oracles.Interpretation) :
    let next := (slotSelectorRecord (model := NativeModel width oracles) scratch order zero one
      suffix oneBit lower upper ordered store permission).1
    (next.read (gapChoice scratch.gap)).toBool = true →
    (next.read (firstChoice scratch)).toBool = false →
    ∀ {N : Nat} (expansion : OrderExpansion N) (gap : Fin expansion.gaps),
    (next.read oneBit).toNat = 1 →
    (next.read (readWord (suffix lower))).toNat = denominator expansion gap →
    let pair := physical.controlCtx.disjointUnion physical.targetCtx physical.separate
    let site := joinedRotation physical.separate physical.localOne physical.localDenominator
      physical.controlWire physical.targetWire physical.controlQubit physical.targetQubit
    paidSlotOperator scratch order zero one suffix oneBit position qubit lower upper ordered
      physical environment store permission =
      (gapHadamards (oracles := oracles) position qubit lower upper ordered).matrix environment *
      physical.view.liftUnitary (physical.placement.liftUnitary
        ((originalOpenRotation pair.quantumLayout oracles site.left site.right
          site.different site.leftDim site.rightDim (sourceAngle expansion gap)).matrix
          environment)) := by
  intro next enabled later N expansion gap oneValue divisor
  dsimp only [next] at enabled later
  dsimp only [paidSlotOperator]
  rw [enabled, later]
  let word := gapHadamards (oracles := oracles) position qubit lower upper ordered
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply congrArg (fun rotation => word.matrix environment * rotation)
  exact placedOpenRotation_operator_eq_sourceAngle physical environment next
    expansion gap oneValue divisor

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
