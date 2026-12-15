/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.InitialX.Original
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Inputs

/-! # Original physical action and ordering of every actual paid preparation stage -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution UnitaryCircuit

noncomputable section

private lemma orderedWord_fold {Operator : Type} [Monoid Operator] (ops : List Operator)
    (start : Operator) :
    ops.foldl (fun earlier next => next * earlier) start =
      ops.foldr (fun next later => later * next) 1 * start := by
  induction ops generalizing start with
  | nil => simp
  | cons first rest ih =>
    simp only [List.foldl_cons, List.foldr_cons]
    rw [ih, mul_assoc]

variable {ctx : RuntimeCtx .quantum} {width N : Nat} {oracles : OracleModel}
    (bank : Bank ctx width) (positive : 0 < N) (fits : N < 2 ^ (width + 1))

variable (placement : Fin (Intrinsic.width (OrderExpansion.canonical N positive)) ↪
      Fin ctx.systemCount)
    (dimensions : ∀ port, ((sourceLayout positive).wire port).dimension =
      (ctx.quantumLayout.wire (placement port)).dimension)
    (sameAddress : ∀ (runtimeBit : Fin (width + 1))
      (sourceBit : Fin (Intrinsic.width (OrderExpansion.canonical N positive))),
      runtimeBit.val = sourceBit.val →
        bank.position runtimeBit = placement (WireAddress.littleEndianWire sourceBit))
    (environment : oracles.Interpretation) (store : Store ctx)

private def gateWord (operator :
    Fin (OrderExpansion.canonical N positive).gaps →
      UnitaryCircuit AlgorithmGate.model oracles (sourceLayout positive)) :
    List (UnitaryOperator ctx.register) :=
  List.ofFn fun gap =>
    operatorAt (sourceLayout positive) ctx.quantumLayout placement dimensions
      ((operator gap).matrix environment)

include dimensions in
private lemma placedWord (operator :
    Fin (OrderExpansion.canonical N positive).gaps →
      UnitaryCircuit AlgorithmGate.model oracles (sourceLayout positive))
    (name : String) :
    operatorAt (sourceLayout positive) ctx.quantumLayout placement dimensions
      ((UnitaryCircuit.indexedProduct name (OrderExpansion.canonical N positive).gaps
        (.identity AlgorithmGate.model oracles (sourceLayout positive)) operator).matrix
        environment) =
        (gateWord positive placement dimensions environment operator).foldr
          (fun next later => later * next) 1 := by
  rw [UnitaryCircuit.indexedProduct_matrix, UnitaryCircuit.identity_matrix, place_word,
    operatorAt_one, List.map_ofFn, orderedWord_fold, mul_one]
  rfl

include fits dimensions sameAddress in
/-- Every live paid gap equals the original placed word, at exactly the original chronological
index and the original physical control and target, including spectators. -/
lemma Bank.gapOperator_eq_intrinsic
    (layout : SlotOperandLayout bank.scratch (readWord bank.order) (readWord bank.zero)
      (readWord bank.one) bank.suffix (readWord bank.oneBit))
    (values : SlotValues (readWord bank.order) (readWord bank.zero) (readWord bank.one)
      bank.suffix (readWord bank.oneBit) N store) :
    gapOperator bank environment store =
      operatorAt (sourceLayout positive) ctx.quantumLayout placement dimensions
        ((UnitaryCircuit.indexedProduct "sv24-intrinsic-gaps"
          (OrderExpansion.canonical N positive).gaps
          (.identity AlgorithmGate.model oracles (sourceLayout positive))
          (Intrinsic.gapStage oracles (OrderExpansion.canonical N positive))).matrix
          environment) := by
  rw [bank.gapOperator_eq_original positive fits layout environment store values,
    placedWord positive placement dimensions environment]
  let expansion := OrderExpansion.canonical N positive
  let source := sourceLayout positive
  let physical := operatorAt source ctx.quantumLayout placement dimensions
  have each (gap : Fin expansion.gaps) :
      nativeGapAt bank.position bank.qubit (originalGapPair positive fits gap) environment
          (sourceAngle expansion gap) (decide (gap.val = 0)) =
        physical ((Intrinsic.gapStage oracles expansion gap).matrix environment) :=
    nativeGapAt_eq_intrinsic positive fits bank.position bank.qubit placement dimensions
      sameAddress gap environment
  dsimp only [physical, source, expansion] at each
  dsimp only [gateWord]
  simp only [each]

include fits dimensions sameAddress in
/-- The actual initial X word applies to the old set-bit endpoints in the same order. -/
lemma Bank.initialX_eq_intrinsic (layout : bank.PrefixLayout)
    (values : SlotValues (readWord bank.order) (readWord bank.zero) (readWord bank.one)
      bank.suffix (readWord bank.oneBit) N store) :
    bank.initialXOperator environment store =
      operatorAt (sourceLayout positive) ctx.quantumLayout placement dimensions
        ((Intrinsic.initialX oracles (OrderExpansion.canonical N positive)).matrix
          environment) := by
  unfold Intrinsic.initialX
  rw [bank.initialX_eq_original_word environment layout positive fits store values,
    placedWord positive placement dimensions environment]
  let expansion := OrderExpansion.canonical N positive
  let source := sourceLayout positive
  let physical := operatorAt source ctx.quantumLayout placement dimensions
  have each (gap : Fin expansion.gaps) :
      initialXAt bank environment (originalRight positive fits gap) =
        physical ((Intrinsic.xAt oracles expansion
          (Intrinsic.wire expansion (rightIndex expansion gap))).matrix environment) := by
    let target := Intrinsic.wire expansion (rightIndex expansion gap)
    have same : bank.position (originalRight positive fits gap) = placement target :=
      rightAddress positive fits bank.position placement sameAddress gap
    change (Gate.singleQubitAt ctx.quantumLayout oracles Gate.XOp _ _).matrix environment =
      physical ((Gate.singleQubitAt source oracles Gate.XOp target (by rfl)).matrix environment)
    dsimp only [physical]
    rw [operatorAt_singleQubit]
    exact singleQubitAt_samePort ctx.quantumLayout environment _ same _ _
  dsimp only [physical, source, expansion] at each
  dsimp only [gateWord]
  simp only [each]

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
