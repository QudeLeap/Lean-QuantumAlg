/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Record
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Schedule.Native

/-! # The concrete bank gap phase uses precisely the checked original native order -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    (bank : Bank ctx width)

/-- The actual final phase reads every native angle from the same preserved suffix scan. -/
lemma Bank.gapOperator_eq_original {N : Nat} (positive : 0 < N)
    (fits : N < 2 ^ (width + 1))
    (layout : SlotOperandLayout bank.scratch (readWord bank.order) (readWord bank.zero)
      (readWord bank.one) bank.suffix (readWord bank.oneBit))
    (environment : oracles.Interpretation) (store : Store ctx)
    (values : SlotValues (readWord bank.order) (readWord bank.zero) (readWord bank.one)
      bank.suffix (readWord bank.oneBit) N store) :
    let expansion := OrderExpansion.canonical N positive
    let source (gap : Fin expansion.gaps) :=
      nativeGapAt bank.position bank.qubit (originalGapPair positive fits gap) environment
        (sourceAngle expansion gap) (decide (gap.val = 0))
    gapOperator bank environment store = (List.ofFn source).foldr (fun item later => later * item) 1
    :=
  paidGapSlots_eq_original_word bank.scratch (readWord bank.order) (readWord bank.zero)
    (readWord bank.one) bank.suffix (readWord bank.oneBit)
    bank.position bank.qubit bank.openRotation environment false positive fits layout store values

/-- The routed bank has no native gap stage when the source expansion has only one bit. -/
lemma Bank.gapOperator_eq_one {N : Nat} (positive : 0 < N)
    (fits : N < 2 ^ (width + 1))
    (noGaps : (OrderExpansion.canonical N positive).gaps = 0)
    (layout : SlotOperandLayout bank.scratch (readWord bank.order) (readWord bank.zero)
      (readWord bank.one) bank.suffix (readWord bank.oneBit))
    (environment : oracles.Interpretation) (store : Store ctx)
    (values : SlotValues (readWord bank.order) (readWord bank.zero) (readWord bank.one)
      bank.suffix (readWord bank.oneBit) N store) :
    gapOperator bank environment store = 1 := by
  have exactWord := bank.gapOperator_eq_original positive fits layout environment store values
  dsimp only at exactWord
  rw [exactWord]
  have empty : ∀ (source : Fin (OrderExpansion.canonical N positive).gaps →
      UnitaryOperator ctx.register), List.ofFn source = [] := by
    intro source
    apply List.eq_nil_iff_length_eq_zero.mpr
    rw [List.length_ofFn, noGaps]
  rw [empty]
  rfl

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
