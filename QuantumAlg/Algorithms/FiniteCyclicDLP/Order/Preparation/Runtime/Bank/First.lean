/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Inputs
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Slot.Readback

/-! # Read the actual native first-rotation path back from the complete bank record -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

section Projection

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    (body : SlotPair width → Circuit (BankModel width oracles) ctx ctx false)
    (record : ∀ pair, Store ctx → Store ctx × (body pair).Path)

private def slotPathAt :
    (pairs : List (SlotPair width)) → (index : Fin pairs.length) →
      (slotFold body pairs).Path → (body (pairs.get index)).Path
  | [], index, _ => index.elim0
  | pair :: tail, index, path =>
      Fin.cases (motive := fun i => (body ((pair :: tail).get i)).Path)
        path.1 (fun i => slotPathAt tail i path.2) index

private def slotBefore :
    (pairs : List (SlotPair width)) → Fin pairs.length → Store ctx → Store ctx
  | [], index, _ => index.elim0
  | pair :: tail, index, store =>
      Fin.cases store (fun i => slotBefore tail i (record pair store).1) index

private lemma slotFoldRecord_at (pairs : List (SlotPair width)) (index : Fin pairs.length)
    (store : Store ctx) :
    slotPathAt body pairs index (slotFoldRecord body record pairs store).2 =
      (record (pairs.get index) (slotBefore body record pairs index store)).2 := by
  induction pairs generalizing store with
  | nil => exact index.elim0
  | cons pair tail ih =>
    refine Fin.cases ?_ (fun i => ?_) index
    · rfl
    · exact ih i (record pair store).1

private lemma slotBefore_preserves (invariant : Store ctx → Prop)
    (step : ∀ pair store, invariant store → invariant (record pair store).1)
    (pairs : List (SlotPair width)) (index : Fin pairs.length) (store : Store ctx)
    (initial : invariant store) :
    invariant (slotBefore body record pairs index store) := by
  induction pairs generalizing store with
  | nil => exact index.elim0
  | cons pair tail ih =>
    refine Fin.cases initial (fun i => ?_) index
    exact ih i _ (step pair store initial)

end Projection

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel} (bank : Bank ctx width)

local notation "orders" => readWord (Bank.order bank)
local notation "zeros" => readWord (Bank.zero bank)
local notation "ones" => readWord (Bank.one bank)
local notation "numerator" => readWord (Bank.oneBit bank)
local notation "slotCode" => bankGapSlot (oracles := oracles) bank
local notation "slotRecord" => bankGapSlotRecord (oracles := oracles) bank
local notation "pairs" => slotPairs width

private def readyStore (store : Store ctx) : Store ctx :=
  (bank.initialXRecord (oracles := oracles) (bank.seededStore (oracles := oracles) store)).1

/-- Project one physical slot from the retained actual bank history. -/
def Bank.gapPathInRecord (index : Fin (pairs).length)
    (path : (bank.circuit (oracles := oracles)).Path) :
    (slotCode ((pairs).get index)).Path :=
  slotPathAt slotCode pairs index path.2.2.2

/-- The slot observation is a projection of the complete actual bank record. -/
def Bank.gapPathAt (index : Fin (pairs).length) (store : Store ctx) :
    (slotCode ((pairs).get index)).Path :=
  bank.gapPathInRecord (oracles := oracles) index (bank.record (oracles := oracles) store).2

private abbrev BankGapBranch (index : Fin (pairs).length) :=
  let pair := (pairs).get index
  RecordedBranch (oracles := oracles)
    (ports := (bank.position pair.1, bank.position pair.2.val)) (bank.openRotation pair)

/-- The retained choice and gate operands at this slot in the actual bank path. -/
def Bank.gapBranchInRecord (index : Fin (pairs).length)
    (path : (bank.circuit (oracles := oracles)).Path) :
    BankGapBranch (oracles := oracles) bank index :=
  (bank.gapPathInRecord (oracles := oracles) index path).2

private def bankGapBranch (index : Fin (pairs).length) (store : Store ctx) :
    BankGapBranch (oracles := oracles) bank index :=
  bank.gapBranchInRecord (oracles := oracles) index (bank.record (oracles := oracles) store).2

/-- The real gate-path projection reads the first source divisor, including earlier idle slots. -/
lemma Bank.firstRotation_readback (captured : bank.InputLayout) (prefixLayout : bank.PrefixLayout)
    (store : Store ctx) {N : Nat} (positive : 0 < N) (fits : N < 2 ^ (width + 1))
    (readOrder : (store.read orders).toNat = N)
    (index : Fin (pairs).length) (gap : Fin (OrderExpansion.canonical N positive).gaps)
    (first : gap.val = 0) (matching : (pairs).get index = originalGapPair positive fits gap) :
    ∃ words : AlgorithmGate.Ratio.Words 1 (width + 1),
      bankGapBranch (oracles := oracles) bank index store = Sum.inl (Sum.inl words, ()) ∧
        words.1.val = 1 ∧ words.2.val = denominator (OrderExpansion.canonical N positive) gap :=
    by
  let ready := readyStore (oracles := oracles) bank store
  let current := slotBefore slotCode slotRecord pairs index ready
  let invariant := SlotValues orders zeros ones bank.suffix numerator N
  have paid := bank.classical_slotValues (oracles := oracles) captured store readOrder
  have kept : invariant ready :=
    bank.initialX_slotValues (oracles := oracles) prefixLayout
      (bank.seededStore (oracles := oracles) store) paid
  have preserves (pair : SlotPair width) (input : Store ctx) (valid : invariant input) :
      invariant (slotRecord pair input).1 :=
    paidSlot_slotValues bank.scratch orders zeros ones bank.suffix numerator bank.position
      bank.qubit pair.1 pair.2.val pair.2.property (bank.openRotation pair) N input valid
      prefixLayout.operands.orderFree prefixLayout.operands.zeroFree prefixLayout.operands.oneFree
      prefixLayout.operands.oneBitFree prefixLayout.operands.suffixFree false
  have currentPaid : invariant current :=
    slotBefore_preserves slotCode slotRecord invariant preserves pairs index ready kept
  change ∃ words : AlgorithmGate.Ratio.Words 1 (width + 1),
    (slotPathAt slotCode pairs index (slotFoldRecord slotCode slotRecord pairs ready).2).2 =
      Sum.inl (Sum.inl words, ()) ∧ words.1.val = 1 ∧
        words.2.val = denominator (OrderExpansion.canonical N positive) gap
  rw [slotFoldRecord_at]
  exact paidSlot_first_original_path bank.scratch orders zeros ones bank.suffix numerator
    bank.position bank.qubit ((pairs).get index) (bank.openRotation ((pairs).get index))
    false current positive fits gap first prefixLayout.operands currentPaid matching

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
