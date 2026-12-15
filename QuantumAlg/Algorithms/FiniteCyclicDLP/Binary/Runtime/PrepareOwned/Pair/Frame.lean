/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.Pair
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Service.Operator
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.Pair.Frame
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport

/-! # The physical view and idle service preserve the same genuine frame reads -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace OrderPreparation.Runtime

noncomputable section

private def RecordKeepsReads {outer inner : RuntimeCtx .quantum} {Path : Type}
    (transport : Transport outer inner) (record : Store inner → Store inner × Path) : Prop :=
  ∀ (store : Store inner) {shape : CShape} (ref : CStorageRef outer shape),
    (record store).1.read (transport.liftInput (.storage ref)) =
      store.read (transport.liftInput (.storage ref))

variable {outer viewed left right : RuntimeCtx .quantum}
    {width : Nat} {oracles : OracleModel} {separate : RuntimeCtx.StorageDisjoint left right}
    {first : Bank left width} {second : Bank right width}
    (view : OwnedLayoutView outer viewed) (placement : BankPlacement separate first second viewed)
    (borrowed : CInputRef viewed (.unsignedWord (width + 1))) (services : ClassicalOracleModel)

/-- Both paid banks leave an actual outer cell unchanged when it lies in their common frame. -/
lemma preparePair_frame_read {shape : CShape}
    (observed : CStorageRef outer shape) (original : CStorageRef placement.embedding.frame shape)
    (reading : placement.embedding.frameInput (.storage original) =
      .storage (view.storage observed))
    (leftAside : placement.leftOrder.key ≠ (view.storage observed).key)
    (rightAside : placement.rightOrder.key ≠ (view.storage observed).key)
    (store : Store outer) :
    ((pairRecord (oracles := oracles) view placement borrowed services store).1).read
      (.storage observed) = store.read (.storage observed) := by
  let child := twoBankPreparation (oracles := oracles) placement borrowed
  let record := twoBankPreparationRecord (oracles := oracles) placement borrowed
    first.record second.record
  let observedRead : CInputRef viewed shape := .storage (view.storage observed)
  let initial := view.store store
  let next := (keepServiceRecord services child record initial).1
  have asideLeft : placement.leftOrder.key ∉ observedRead.storageKeys := by
    simpa only [observedRead, CInputRef.storageKeys, List.mem_singleton] using leftAside
  have asideRight : placement.rightOrder.key ∉ observedRead.storageKeys := by
    simpa only [observedRead, CInputRef.storageKeys, List.mem_singleton] using rightAside
  have placed := twoBankPreparation_frame_read (oracles := oracles) placement borrowed
    (.storage original) initial (reading.symm ▸ asideLeft) (reading.symm ▸ asideRight)
  rw [reading] at placed
  have unframed : next = (record initial).1 :=
    keepServiceRecord_store services child record initial
  have reopened := view.store_read (view.store.symm next) observed
  have initialRead := view.store_read store observed
  rw [Equiv.apply_symm_apply] at reopened
  change (view.store.symm next).read (.storage observed) = _
  exact reopened.symm.trans ((congrArg (fun value => value.read observedRead) unframed).trans
    (placed.trans initialRead))

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
