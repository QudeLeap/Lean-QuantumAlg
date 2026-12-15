/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Slot.Exact

/-! # Read the integer operands from the real first native rotation's retained path -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    (scratch : SlotScratch ctx width)
    (order zero one : CInputRef ctx (.unsignedWord (width + 1)))
    (suffix : Fin (width + 1) → CWriteRef ctx (.unsignedWord (width + 1)))
    (oneBit : CInputRef ctx (.unsignedWord 1))
    (position : Fin (width + 1) ↪ Fin ctx.systemCount)
    (qubit : ∀ index, (ctx.quantumLayout.wire (position index)).dimension = 2)
    (pair : SlotPair width)
    (physical : OpenRotationPlacement (position pair.1) (position pair.2.val)
      oneBit (readWord (suffix pair.1)))
    (permission : Bool) (store : Store ctx)

private abbrev firstRotationOperands :
    AlgorithmGate.Ratio.Words 1 (width + 1) :=
  (rotationApplication oneBit (readWord (suffix pair.1)) 0 (position pair.2.val)
    (qubit pair.2.val)).readWords
      (selectedStore (oracles := oracles) scratch order zero one suffix oneBit pair
        permission store)

private abbrev RecordedBranch {scope : RuntimeCtx .quantum} {capacity : Nat}
    {ports : Fin scope.systemCount × Fin scope.systemCount}
    {one : CInputRef scope (.unsignedWord 1)} {word : CInputRef scope (.unsignedWord capacity)}
    {oracles : OracleModel} (routing : OpenRotationPlacement ports.1 ports.2 one word) :=
  ((AlgorithmGate.Ratio.Words 1 capacity ⊕
    (placedOpenRotation (oracles := oracles) routing).Path) × Unit) ⊕ Unit

private def actualBranch :
    RecordedBranch (oracles := oracles) (ports := (position pair.1, position pair.2.val))
      physical :=
  (paidSlotRecord (oracles := oracles) scratch order zero one suffix oneBit position qubit
    pair.1 pair.2.val pair.2.property physical store permission).2.2

/-- The actual first-arm history contains the paid operands and the following native H word. -/
lemma paidSlot_first_original_path {N : Nat} (positive : 0 < N) (fits : N < 2 ^ (width + 1))
    (gap : Fin (OrderExpansion.canonical N positive).gaps) (isFirst : gap.val = 0)
    (layout : SlotOperandLayout scratch order zero one suffix oneBit)
    (values : SlotValues order zero one suffix oneBit N store)
    (same : pair = originalGapPair positive fits gap) :
    ∃ words : AlgorithmGate.Ratio.Words 1 (width + 1),
      actualBranch (oracles := oracles) scratch order zero one suffix oneBit position qubit
          pair physical permission store = Sum.inl (Sum.inl words, ()) ∧
        words.1.val = 1 ∧
        words.2.val = denominator (OrderExpansion.canonical N positive) gap := by
  let readback := firstRotationOperands (oracles := oracles) scratch order zero one suffix oneBit
    position qubit pair permission store
  obtain ⟨active, first, numerator, divisor⟩ := paidSlot_originalGap_inputs (oracles := oracles)
    scratch order zero one suffix oneBit pair permission store positive fits gap layout values same
  have runsFirst := first.trans (decide_eq_true isFirst)
  refine ⟨readback, ?_, ?_, ?_⟩
  · unfold actualBranch paidSlotRecord gapCodeRecord
    dsimp only [Circuit.sequenceStoreRecord, Circuit.ifBitStoreRecord,
      Circuit.conditionalStoreRecord, firstRotationOperands]
    unfold selectedStore at active runsFirst
    rw [ite_eq_left active, ite_eq_left runsFirst]
    rfl
  · exact numerator
  · exact divisor

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
