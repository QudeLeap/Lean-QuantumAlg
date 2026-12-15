/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Slot.Exact
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Physical
import all QuantumAlg.Components.Gates.SingleQubit.Placement

/-! # Each paid active gap retains the original native physical ports -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution UnitaryCircuit

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width N : Nat} {oracles : OracleModel}
    (positive : 0 < N) (fits : N < 2 ^ (width + 1))
    (position : Fin (width + 1) ↪ Fin ctx.systemCount)
    (qubit : ∀ index, (ctx.quantumLayout.wire (position index)).dimension = 2)

private abbrev sourceLayout {N : Nat} (positive : 0 < N) :
    QuantumLayout (Intrinsic.width (OrderExpansion.canonical N positive)) :=
  Intrinsic.layout (OrderExpansion.canonical N positive)

variable (placement : Fin (Intrinsic.width (OrderExpansion.canonical N positive)) ↪
      Fin ctx.systemCount)
    (dimensions : ∀ port, ((sourceLayout positive).wire port).dimension =
      (ctx.quantumLayout.wire (placement port)).dimension)
    (sameAddress : ∀ (runtimeBit : Fin (width + 1))
      (sourceBit : Fin (Intrinsic.width (OrderExpansion.canonical N positive))),
      runtimeBit.val = sourceBit.val →
        position runtimeBit = placement (WireAddress.littleEndianWire sourceBit))

include dimensions in
private lemma place_word (word : List (UnitaryOperator (sourceLayout positive).register))
    (start : UnitaryOperator (sourceLayout positive).register) :
    let placed := operatorAt (sourceLayout positive) ctx.quantumLayout placement dimensions
    placed (word.foldl (fun earlier next => next * earlier) start) =
      (word.map placed).foldl (fun earlier next => next * earlier) (placed start) := by
  dsimp only
  induction word generalizing start with
  | nil => rfl
  | cons next word ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih, operatorAt_mul]

include sameAddress in
private lemma leftAddress (gap : Fin (OrderExpansion.canonical N positive).gaps) :
    let expansion := OrderExpansion.canonical N positive
    position (originalGapPair positive fits gap).1 =
      placement (Intrinsic.wire expansion (leftIndex expansion gap)) :=
  sameAddress _ _ rfl

include sameAddress in
private lemma rightAddress (gap : Fin (OrderExpansion.canonical N positive).gaps) :
    let expansion := OrderExpansion.canonical N positive
    position (originalGapPair positive fits gap).2.val =
      placement (Intrinsic.wire expansion (rightIndex expansion gap)) :=
  sameAddress _ _ rfl

include dimensions in
private lemma place_separated
    (left right : Fin (Intrinsic.width (OrderExpansion.canonical N positive)))
    (before : left.val < right.val)
    (body : UnitaryCircuit AlgorithmGate.model oracles Gate.OpenControl.layout)
    (ports : Fin 2 ↪ Fin ctx.systemCount)
    (portDims : ∀ i,
      (Gate.OpenControl.layout.wire i).dimension = (ctx.quantumLayout.wire (ports i)).dimension)
    (portLeft : ports 0 = placement left) (portRight : ports 1 = placement right)
    (environment : oracles.Interpretation) :
    operatorAt (sourceLayout positive) ctx.quantumLayout placement dimensions
      ((onBinarySeparated left right before body).matrix environment) =
      operatorAt Gate.OpenControl.layout ctx.quantumLayout ports portDims
        (body.matrix environment) := by
  have same : (separatedPorts left right before).trans placement = ports := by
    apply Function.Embedding.ext
    intro index
    fin_cases index
    · exact portLeft.symm
    · exact portRight.symm
  rw [onBinarySeparated_matrix_operatorAt, operatorAt_compose]
  exact operatorAt_congr_ports _ _ same _ _ _

include dimensions sameAddress in
private lemma place_gapHadamards (gap : Fin (OrderExpansion.canonical N positive).gaps)
    (environment : oracles.Interpretation) :
    let expansion := OrderExpansion.canonical N positive
    let pair := originalGapPair positive fits gap
    operatorAt (sourceLayout positive) ctx.quantumLayout placement dimensions
      ((Intrinsic.gapHadamards oracles expansion gap).matrix environment) =
      (gapHadamards (oracles := oracles) position qubit pair.1 pair.2.val
        pair.2.property).matrix environment := by
  dsimp only
  unfold Intrinsic.gapHadamards gapHadamards
  rw [indexedProduct_matrix, indexedProduct_matrix, identity_matrix, identity_matrix,
    place_word, operatorAt_one, List.map_ofFn]
  apply congrArg (fun word : List (UnitaryOperator ctx.register) =>
    word.foldl (fun earlier next => next * earlier) 1)
  apply congrArg List.ofFn
  funext offset
  let expansion := OrderExpansion.canonical N positive
  let pair := originalGapPair positive fits gap
  let index : Fin (width + 1) := ⟨pair.1.val + offset.val, by
    have upper := pair.2.val.isLt
    have within := offset.isLt
    change offset.val < pair.2.val.val - pair.1.val at within
    omega⟩
  let target := Intrinsic.gapBit expansion gap offset
  have different : position pair.2.val ≠ position index := by
    intro same
    have equal := congrArg Fin.val (position.injective same)
    have inside := offset.isLt
    change offset.val < pair.2.val.val - pair.1.val at inside
    change pair.2.val.val = pair.1.val + offset.val at equal
    omega
  have leftPort := rightAddress positive fits position placement sameAddress gap
  have rightPort : position index = placement (Intrinsic.logicalWire expansion target) :=
    sameAddress index target rfl
  change operatorAt (sourceLayout positive) ctx.quantumLayout placement dimensions
      ((onBinarySeparated _ _ _ (Gate.OpenControl.hadamard oracles)).matrix environment) =
      (openHadamard (oracles := oracles) (position pair.2.val) (position index) different
        (qubit pair.2.val) (qubit index)).matrix environment
  unfold openHadamard
  rw [placeAt_matrix]
  exact place_separated positive placement dimensions _ _ _ _ _ _ leftPort rightPort environment

include dimensions sameAddress in
/-- Every actual active slot has the original Y-rotation orientation, H offsets and angle. -/
lemma nativeGapAt_eq_intrinsic (gap : Fin (OrderExpansion.canonical N positive).gaps)
    (environment : oracles.Interpretation) :
    let expansion := OrderExpansion.canonical N positive
    let pair := originalGapPair positive fits gap
    nativeGapAt position qubit pair environment (sourceAngle expansion gap)
        (decide (gap.val = 0)) =
      operatorAt (sourceLayout positive) ctx.quantumLayout placement dimensions
        ((Intrinsic.gapStage oracles expansion gap).matrix environment) := by
  intro expansion pair
  let target := Intrinsic.wire expansion (rightIndex expansion gap)
  let control := Intrinsic.wire expansion (leftIndex expansion gap)
  have rightWire := rightAddress positive fits position placement sameAddress gap
  have leftWire := leftAddress positive fits position placement sameAddress gap
  dsimp only [nativeGapAt, Intrinsic.gapStage]
  rw [seq_matrix, operatorAt_mul, place_gapHadamards positive fits position qubit placement
    dimensions sameAddress gap environment]
  apply congrArg (fun rotation => (gapHadamards (oracles := oracles) position qubit
    pair.1 pair.2.val pair.2.property).matrix environment * rotation)
  by_cases first : gap.val = 0
  · simp only [first, decide_true, ↓reduceIte]
    have oneWire : (Intrinsic.rotYAt oracles expansion target
        (sourceAngle expansion gap)).matrix environment =
      (Gate.singleQubitAt (sourceLayout positive) oracles (rotYOp (sourceAngle expansion gap))
        target (by rfl)).matrix environment := by
      rw [Intrinsic.rotYAt, onBinaryWire_matrix_operatorAt, Intrinsic.singleQubit]
      rw [operatorAt_singleQubit]
      rfl
    rw [oneWire, operatorAt_singleQubit]
    exact singleQubitAt_samePort ctx.quantumLayout environment _ rightWire _ _
  · simp only [first, decide_false, Bool.false_eq_true, ↓reduceIte]
    symm
    exact place_separated positive placement dimensions target control _ _
      (sourceGapPorts position pair) (sourceGapDims position qubit pair) rightWire leftWire
      environment

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
