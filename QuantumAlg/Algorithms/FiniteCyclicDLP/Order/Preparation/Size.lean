/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Native
import all QuantumAlg.Components.Gates.OpenControl.Construction
import all QuantumAlg.Components.Gates.Hadamard.Layer
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Separated
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Middle
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Wire
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Binary
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Core.Base.UnitaryCircuit.Tensor

/-! # Syntax written by the intrinsic preparation schedule -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Native

open scoped BigOperators

noncomputable section

private lemma castLayout_size {gates : GateModel} {oracles : OracleModel}
    {width : Nat} {before after : QuantumLayout width}
    (body : UnitaryCircuit gates oracles before) (same : before = after) :
    (body.castLayout same).size = body.size := by
  cases same
  rfl

private lemma tensor_size {gates : GateModel} {oracles : OracleModel}
    {leftWidth rightWidth : Nat}
    {leftLayout : QuantumLayout leftWidth} {rightLayout : QuantumLayout rightWidth}
    (left : UnitaryCircuit gates oracles leftLayout)
    (right : UnitaryCircuit gates oracles rightLayout)
    (apart : List.Disjoint leftLayout.identities rightLayout.identities) :
    (left.tensor right apart).size = 1 + left.size + right.size :=
  rfl

private lemma hadamardLayer_size (oracles : OracleModel) (width : Nat) :
    (Gate.HadamardLayer.circuit oracles width).size = 2 * width + 1 := by
  induction width with
  | zero => rfl
  | succ width previous =>
    rw [Gate.HadamardLayer.circuit, castLayout_size, tensor_size, previous]
    have step : (Gate.singleQubitAt (Gate.HadamardLayer.lastLayout width) oracles
      Gate.HOp 0 (Gate.HadamardLayer.hadamardLayer_last_dimension width)).size = 1 := rfl
    rw [step]
    omega

private lemma separated_size {gates : GateModel} {oracles : OracleModel}
    {width : Nat} (left right : Fin width) (order : left.val < right.val)
    (body : UnitaryCircuit gates oracles (QuantumSignature.qubits 2).canonicalPlacement.layout) :
    (UnitaryCircuit.onBinarySeparated left right order body).size = 3 + body.size := by
  simp only [UnitaryCircuit.onBinarySeparated, UnitaryCircuit.castQubitWidth_size,
    UnitaryCircuit.unitaryCircuit_onBinaryPrefix_size,
    UnitaryCircuit.unitaryCircuit_onBinarySuffix_size, UnitaryCircuit.onBinaryMiddle,
    UnitaryCircuit.unitaryCircuit_embed_size, UnitaryCircuit.unitaryCircuit_relabel_size]
  omega

private lemma openHadamard_size (oracles : OracleModel) :
    (Gate.OpenControl.hadamard oracles).size ≤ 16 := by
  simp only [Gate.OpenControl.hadamard, Gate.OpenControl.parallelPair, castLayout_size,
    tensor_size, UnitaryCircuit.unitaryCircuit_seq_size,
    UnitaryCircuit.unitaryCircuit_macroCall_size]
  change 10 ≤ 16
  decide

private lemma openRightRotation_size (oracles : OracleModel) (angle : Real) :
    (Gate.OpenControl.rotYRight oracles angle).size ≤ 14 := by
  simp only [Gate.OpenControl.rotYRight, Gate.OpenControl.rotY,
    Gate.OpenControl.parallelPair, castLayout_size, tensor_size,
    UnitaryCircuit.unitaryCircuit_seq_size, UnitaryCircuit.unitaryCircuit_macroCall_size,
    UnitaryCircuit.unitaryCircuit_placeAt_size]
  change 13 ≤ 14
  decide

private lemma gapStage_size_le {N : Nat} (oracles : OracleModel) (expansion : OrderExpansion N)
    (gap : Fin expansion.gaps) :
    (Intrinsic.gapStage oracles expansion gap).size ≤ 20 + 20 * gapWidth expansion gap := by
  have rotation : ∀ (right left : Fin (Intrinsic.width expansion)) (order : right.val < left.val)
      (angle : Real),
      (UnitaryCircuit.onBinarySeparated right left order
        (Gate.OpenControl.rotYRight oracles angle)).size ≤ 17 := by
    intro right left order angle
    rw [separated_size]
    exact Nat.add_le_add_left (openRightRotation_size oracles angle) _
  have gapH : (Intrinsic.gapHadamards oracles expansion gap).size ≤
      2 + 20 * gapWidth expansion gap := by
    rw [Intrinsic.gapHadamards, UnitaryCircuit.unitaryCircuit_indexedProduct_size,
      UnitaryCircuit.unitaryCircuit_identity_size]
    let step (position : Fin (gapWidth expansion gap)) :=
      UnitaryCircuit.onBinarySeparated
        (Intrinsic.wire expansion (rightIndex expansion gap))
        (Intrinsic.logicalWire expansion (Intrinsic.gapBit expansion gap position))
        (Intrinsic.rightWire_lt_gapWire expansion gap position)
        (Gate.OpenControl.hadamard oracles)
    have each (position : Fin (gapWidth expansion gap)) : (step position).size ≤ 20 := by
      dsimp only [step]
      rw [separated_size]
      exact (Nat.add_le_add_left (openHadamard_size oracles) 3).trans (by decide)
    have all := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (gapWidth expansion gap))))
      (f := fun position => (step position).size) (g := fun _ => 20)
      (fun position _ => each position)
    calc
      _ ≤ 2 + ∑ _position : Fin (gapWidth expansion gap), (20 : Nat) :=
        Nat.add_le_add_left all 2
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        omega
  unfold Intrinsic.gapStage
  rw [UnitaryCircuit.unitaryCircuit_seq_size]
  split
  · have first : (Intrinsic.rotYAt oracles expansion
        (Intrinsic.wire expansion (rightIndex expansion gap))
        (sourceAngle expansion gap)).size = 3 := by
      simp only [Intrinsic.rotYAt, UnitaryCircuit.onBinaryWire,
        UnitaryCircuit.castQubitWidth_size, UnitaryCircuit.unitaryCircuit_onBinaryPrefix_size,
        UnitaryCircuit.unitaryCircuit_onBinarySuffix_size]
      rfl
    omega
  · have next := rotation (Intrinsic.wire expansion (rightIndex expansion gap))
      (Intrinsic.wire expansion (leftIndex expansion gap))
      (Intrinsic.rightWire_lt_leftWire expansion gap) (sourceAngle expansion gap)
    exact (Nat.add_le_add (Nat.add_le_add_left next 1) gapH).trans (by omega)

/-- Count the fixed syntax of the indexed source schedule, including all inactive identities. -/
private def intrinsicCodeAllowance {N : Nat} (expansion : OrderExpansion N) : Nat :=
  8 + expansion.gaps + 2 * expansion.first +
    ∑ gap : Fin expansion.gaps, (20 + 20 * gapWidth expansion gap)

universe u

variable {G : Type u} [Group G]

/-- The original preparation word has a bound derived from the explicit binary gap schedule. -/
lemma source_preparation_size_le (oracles : OracleModel) (P : KnownOrderProblem G)
    (expansion : OrderExpansion P.order) :
    (circuit oracles P expansion).size ≤ intrinsicCodeAllowance expansion := by
  have initial : (Intrinsic.initialX oracles expansion).size = 2 + expansion.gaps := by
    rw [Intrinsic.initialX, UnitaryCircuit.unitaryCircuit_indexedProduct_size,
      UnitaryCircuit.unitaryCircuit_identity_size]
    have each (gap : Fin expansion.gaps) :
        (Intrinsic.xAt oracles expansion
          (Intrinsic.wire expansion (rightIndex expansion gap))).size = 1 := rfl
    simp only [each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.mul_one]
  have low : (Intrinsic.lowHadamards oracles expansion).size = 2 + 2 * expansion.first := by
    rw [Intrinsic.lowHadamards, UnitaryCircuit.castQubitWidth_size,
      UnitaryCircuit.unitaryCircuit_onBinarySuffix_size]
    calc
      _ = 1 + (2 * expansion.first + 1) :=
        congrArg (fun nodes : Nat => 1 + nodes) (hadamardLayer_size oracles expansion.first)
      _ = _ := by omega
  have gaps : (∑ gap : Fin expansion.gaps, (Intrinsic.gapStage oracles expansion gap).size) ≤
      ∑ gap : Fin expansion.gaps, (20 + 20 * gapWidth expansion gap) :=
    Finset.sum_le_sum (fun gap _ => gapStage_size_le oracles expansion gap)
  rw [circuit, padHigh, UnitaryCircuit.castQubitWidth_size,
    UnitaryCircuit.unitaryCircuit_onBinarySuffix_size, Intrinsic.circuit,
    UnitaryCircuit.unitaryCircuit_indexedProduct_size, UnitaryCircuit.unitaryCircuit_seq_size,
    initial, low]
  unfold intrinsicCodeAllowance
  omega

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Native
