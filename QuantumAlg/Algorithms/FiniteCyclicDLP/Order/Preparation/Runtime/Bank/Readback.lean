/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Copy
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Schedule.Order
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Scan.Values

/-! # Read 6 and 7 through the same paid caller copies and no-allocation bank scans -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

noncomputable section

open Execution

private lemma bankSuffix_value {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    (bank : Bank ctx width) (distinct : Function.Injective fun index => (bank.suffix index).key)
    (store : Store ctx) (slot : Fin (width + 1)) :
    let readback := suffixScanRecordWith (model := BankModel width oracles) bank.suffix false
      (readWord bank.order) store
    (readback.1.read (readWord (bank.suffix slot))).toNat =
      (store.read (readWord bank.order)).toNat >>> slot.val := by
  dsimp only
  rw [suffixScan_sameStore]
  exact suffixScan_value (model := BankModel width oracles) bank.suffix distinct
    (readWord bank.order) store slot

variable {left right caller : RuntimeCtx .quantum} {oracles : OracleModel}
    {separate : RuntimeCtx.StorageDisjoint left right}
    {first : Bank left 3} {second : Bank right 3}
    (placement : BankPlacement separate first second caller)
    (borrowed : CInputRef caller (.unsignedWord 4))

private def copiedStores (store : Store caller) : Store left × Store right :=
  ContextUnion.split separate
    (placement.embedding.store (bankCopiesRecord (oracles := oracles) placement borrowed store).1).1

private def bankDenominator {ctx : RuntimeCtx .quantum} (bank : Bank ctx 3)
    (store : Store ctx) (slot : Fin 4) : Nat :=
  let readback := suffixScanRecordWith (model := BankModel 3 oracles) bank.suffix false
    (readWord bank.order) store
  (readback.1.read (readWord (bank.suffix slot))).toNat

/-- The same paid two-bank readback uses the first selected divisor for each supplied order. -/
lemma pairedScan_six_seven
    (leftDistinct : Function.Injective fun index => (first.suffix index).key)
    (rightDistinct : Function.Injective fun index => (second.suffix index).key)
    (leftFresh : placement.leftOrder.key ∉ borrowed.storageKeys)
    (leftNotRight : placement.rightOrder.key ∉ (readWord placement.leftOrder).storageKeys)
    (six seven : Store caller) (sixRead : (six.read borrowed).toNat = 6)
    (sevenRead : (seven.read borrowed).toNat = 7) :
    let sixBanks := copiedStores (oracles := oracles) placement borrowed six
    let sevenBanks := copiedStores (oracles := oracles) placement borrowed seven
    bankDenominator (oracles := oracles) first sixBanks.1 1 = 3 ∧
      bankDenominator (oracles := oracles) second sixBanks.2 1 = 3 ∧
      bankDenominator (oracles := oracles) first sevenBanks.1 0 = 7 ∧
      bankDenominator (oracles := oracles) second sevenBanks.2 0 = 7 := by
  let sixBanks := copiedStores (oracles := oracles) placement borrowed six
  let sevenBanks := copiedStores (oracles := oracles) placement borrowed seven
  have sixValues := bankCopies_both_reads (oracles := oracles) placement borrowed six
    leftFresh leftNotRight
  have sevenValues := bankCopies_both_reads (oracles := oracles) placement borrowed seven
    leftFresh leftNotRight
  change (sixBanks.1.read (readWord first.order)).toNat = _ ∧
    (sixBanks.2.read (readWord second.order)).toNat = _ at sixValues
  change (sevenBanks.1.read (readWord first.order)).toNat = _ ∧
    (sevenBanks.2.read (readWord second.order)).toNat = _ at sevenValues
  rw [sixRead] at sixValues
  rw [sevenRead] at sevenValues
  change bankDenominator (oracles := oracles) first sixBanks.1 1 = 3 ∧
    bankDenominator (oracles := oracles) second sixBanks.2 1 = 3 ∧
    bankDenominator (oracles := oracles) first sevenBanks.1 0 = 7 ∧
    bankDenominator (oracles := oracles) second sevenBanks.2 0 = 7
  unfold bankDenominator
  exact ⟨(bankSuffix_value (oracles := oracles) first leftDistinct sixBanks.1 1).trans
      (by rw [sixValues.1]; decide),
    (bankSuffix_value (oracles := oracles) second rightDistinct sixBanks.2 1).trans
      (by rw [sixValues.2]; decide),
    (bankSuffix_value (oracles := oracles) first leftDistinct sevenBanks.1 0).trans
      (by rw [sevenValues.1]; decide),
    (bankSuffix_value (oracles := oracles) second rightDistinct sevenBanks.2 0).trans
      (by rw [sevenValues.2]; decide)⟩

/-- The bounded first active slots are exactly the paid observations used in the readback. -/
lemma threeBit_origins_six_seven :
    ((slotPairs 3).filter (activePredicate 6)).map
        (fun pair => (pair.1.val, pair.2.val.val)) = [(1, 2)] ∧
      ((slotPairs 3).filter (activePredicate 7)).map
        (fun pair => (pair.1.val, pair.2.val.val)) = [(0, 1), (1, 2)] := by
  decide

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
