/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Record
import all QuantumAlg.Core.Execution.Context.Embedding.Framing
import all QuantumAlg.Core.Execution.Context.Embedding.Union

/-! # Each native bank path is retained by the real caller's parallel preparation history -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

variable {left right caller : RuntimeCtx .quantum}
    {width : Nat} {oracles : OracleModel} {separate : RuntimeCtx.StorageDisjoint left right}
    {first : Bank left width} {second : Bank right width}
    (placement : BankPlacement separate first second caller)
    (borrowed : CInputRef caller (.unsignedWord (width + 1))) (store : Store caller)

/-- Both actual paths follow the paid copies, with no effect of the left writes on right input. -/
lemma twoBankPreparation_parallel_paths :
    let copied := (bankCopiesRecord (oracles := oracles) placement borrowed store).1
    let pair := (placement.embedding.store copied).1
    let children := ContextUnion.split separate pair
    (twoBankPreparationRecord (oracles := oracles) placement borrowed
      first.record second.record store).2.2 =
        ((first.record (oracles := oracles) children.1).2,
          (second.record (oracles := oracles) children.2).2) := by
  let copied := (bankCopiesRecord (oracles := oracles) placement borrowed store).1
  let pair := (placement.embedding.store copied).1
  let leftFrame := ContextEmbedding.alongUnion left right separate
  let rightFrame := ContextEmbedding.alongUnionRight left right separate
  let before := leftFrame.store pair
  let next := (first.record (oracles := oracles) before.1).1
  have secondStable : (rightFrame.store (leftFrame.store.symm (next, before.2))).1 =
      before.2 := by
    dsimp only [rightFrame]
    rw [ContextEmbedding.contextEmbedding_union_store_swap_value]
    change ((leftFrame.store (leftFrame.store.symm (next, before.2))).swap).1 = _
    rw [Equiv.apply_symm_apply]
    rfl
  have original : before = ContextUnion.split separate pair := by
    unfold before leftFrame
    rw [ContextEmbedding.alongUnion_store]
    rfl
  change ((first.record (oracles := oracles) before.1).2,
    (second.record (oracles := oracles)
      (rightFrame.store (leftFrame.store.symm (next, before.2))).1).2) = _
  rw [secondStable, original]

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
