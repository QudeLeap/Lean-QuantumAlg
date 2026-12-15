/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Record
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Copy
import all QuantumAlg.Core.Execution.Context.Embedding.Workspace

/-! # The real pair leaves every spectator read unchanged on its full actual record -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

variable {left right caller : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    {separate : RuntimeCtx.StorageDisjoint left right}
    {first : Bank left width} {second : Bank right width}
    (placement : BankPlacement separate first second caller)
    (borrowed : CInputRef caller (.unsignedWord (width + 1)))

/-- The actual paid copies and parallel child updates preserve every untouched frame read. -/
lemma twoBankPreparation_frame_read {shape : CShape}
    (observed : CInputRef placement.embedding.frame shape)
    (store : Store caller)
    (firstAside : placement.leftOrder.key ∉ (placement.embedding.frameInput observed).storageKeys)
    (secondAside : placement.rightOrder.key ∉
      (placement.embedding.frameInput observed).storageKeys) :
    ((twoBankPreparationRecord (oracles := oracles) placement borrowed
      first.record second.record store).1).read (placement.embedding.frameInput observed) =
      store.read (placement.embedding.frameInput observed) := by
  let read := placement.embedding.frameInput observed
  let firstCopy := loadSuffix borrowed placement.leftOrder
  let secondCopy := loadSuffix borrowed placement.rightOrder
  let copied := (bankCopiesRecord (oracles := oracles) placement borrowed store).1
  have stable : copied.read read = store.read read := by
    change ((store.applyOp firstCopy).applyOp secondCopy).read read = _
    exact (Store.read_applyOp_of_not_mem_storageKeys _ secondCopy read secondAside).trans
      (Store.read_applyOp_of_not_mem_storageKeys store firstCopy read firstAside)
  let pieces := placement.embedding.store copied
  let children := Circuit.parallelStoreRecord separate
    (first.circuit (oracles := oracles)) (second.circuit (oracles := oracles))
    first.record second.record pieces.1
  change (placement.embedding.store.symm (children.1, pieces.2)).read read = _
  exact (placement.embedding.frameInput_read children.1 pieces.2 observed).trans
    ((placement.embedding.split_frameInput_read copied observed).symm.trans stable)

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
