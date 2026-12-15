/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Hadamard

/-! # The actual bank matches the entire original placed native preparation word -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution UnitaryCircuit

noncomputable section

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

private lemma source_parts (environment : oracles.Interpretation) :
    let expansion := OrderExpansion.canonical N positive
    let gaps := UnitaryCircuit.indexedProduct "sv24-intrinsic-gaps" expansion.gaps
      (.identity AlgorithmGate.model oracles (sourceLayout positive))
      (Intrinsic.gapStage oracles expansion)
    (Intrinsic.circuit oracles expansion).matrix environment =
      ((gaps.matrix environment) * (Intrinsic.lowHadamards oracles expansion).matrix environment) *
        (Intrinsic.initialX oracles expansion).matrix environment := by
  dsimp only [Intrinsic.circuit]
  rw [indexedProduct_matrix, indexedProduct_matrix, seq_matrix, identity_matrix]
  rw [orderedWord_fold]
  rw [orderedWord_fold (start := 1)]
  simp only [mul_one, mul_assoc]

include fits dimensions sameAddress in
/-- Exact phase, original chronology and physical wire action of the complete paid bank. -/
lemma Bank.operator_eq_source
    (layout : bank.InputLayout) (prefixLayout : bank.PrefixLayout)
    (orderValue : (store.read (readWord bank.order)).toNat = N) :
    bank.operator environment store =
      operatorAt (sourceLayout positive) ctx.quantumLayout placement dimensions
        ((Intrinsic.circuit oracles (OrderExpansion.canonical N positive)).matrix
          environment) := by
  let scanned := bank.seededStore (oracles := oracles) store
  let ready := (bank.initialXRecord (oracles := oracles) scanned).1
  have operands := bank.classical_slotValues (oracles := oracles) layout store orderValue
  have retained := bank.initialX_slotValues (oracles := oracles) prefixLayout scanned operands
  have sourceX := bank.initialX_eq_intrinsic positive fits placement dimensions sameAddress
    environment scanned prefixLayout operands
  have sourceH := bank.lowHadamard_sourceMask layout prefixLayout environment store positive
    orderValue
  have placedH := bank.source_lowHadamards_eq_maskedProduct positive fits placement dimensions
    sameAddress environment
  have sourceGaps := bank.gapOperator_eq_intrinsic positive fits placement dimensions sameAddress
    environment ready prefixLayout.operands retained
  change (gapOperator bank environment ready * bank.lowHadamards.operator environment ready) *
    bank.initialXOperator environment scanned = _
  rw [sourceX, sourceH, ← placedH, sourceGaps, source_parts positive environment,
    operatorAt_mul, operatorAt_mul]

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
