/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Owned
import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Partition
import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Index.Keys

/-! # Typed paid preparation banks built from the actual allocated word and flag cells -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace Cells.Partition Gate.ClassicalMask OrderPreparation.Runtime

noncomputable section

private def bankScalarShapes (width : Nat) : List CShape :=
  let word := CShape.unsignedWord (width + 1)
  [word, word, word, .unsignedWord 1, word, word, .bit, .bit, .unsignedWord 1, .bit]

private def suffixShapes (width : Nat) : List CShape :=
  List.ofFn (fun _ : Fin (width + 1) => .unsignedWord (width + 1))

/-- Every original preparation word and flag has its own cell in the fixed allocator. -/
def bankWorkShapes (width : Nat) : List CShape :=
  bankScalarShapes width ++
    (suffixShapes width ++ (copyShapes (width + 1) ++
      (copyShapes (width + 1) ++ copyShapes (width + 1))))

variable {ctx : RuntimeCtx .quantum} {width : Nat}

/-- Fill one already-live exponent bank from exactly the existing fixed paid native routine. -/
def bankFromCells (target : OwnedTarget ctx (width + 1))
    (cells : Cells ctx (bankWorkShapes width)) (distinct : cells.Distinct) : Bank ctx width :=
  let partition := split (bankScalarShapes width) cells
  let fields := partition.1
  let suffixFlags := split (suffixShapes width) partition.2
  let suffix := suffixFlags.1
  let hFlags := split (copyShapes (width + 1)) suffixFlags.2
  let h := hFlags.1
  let byBit := split (copyShapes (width + 1)) hFlags.2
  let negated := byBit.1
  let select := byBit.2
  let scalarAt (index : Fin 10) : Fin (bankScalarShapes width).length :=
    ⟨index.val, index.isLt⟩
  let order := (cellAt fields (scalarAt 0)).ref
  let zero := (cellAt fields (scalarAt 1)).ref
  let one := (cellAt fields (scalarAt 2)).ref
  let oneBitIndex := scalarAt 3
  let oneBit := (cellAt fields oneBitIndex).ref
  let limit := (cellAt fields (scalarAt 4)).ref
  let residue := (cellAt fields (scalarAt 5)).ref
  let selected := (cellAt fields (scalarAt 6)).ref
  let first := (cellAt fields (scalarAt 7)).ref
  let low := (cellAt fields (scalarAt 8)).ref
  let upper := (cellAt fields (scalarAt 9)).ref
  let readSuffix := refAt (fun _ : Fin (width + 1) => .unsignedWord (width + 1)) suffix
  have separated := (split_distinct (bankScalarShapes width) cells distinct).2
  have hDistinct := (split_distinct (copyShapes (width + 1)) suffixFlags.2
    (split_distinct (suffixShapes width) partition.2 separated).2).1
  Bank.onOwned target order zero one oneBit readSuffix ⟨⟨limit, residue, selected⟩, first,
    low, upper⟩ h hDistinct (workspaceBit negated) (workspaceBit select) (by
      intro index
      have keys : (fields.keys ++ partition.2.keys).Nodup := by
        rw [split_keys (bankScalarShapes width) cells]
        exact Cells.workspaceCells_distinct_keys_nodup cells distinct
      have literal : oneBit.key ∈ fields.keys :=
        workspaceCells_cellAt_key_mem_keys fields oneBitIndex
      have suffixKey : (readSuffix index).key ∈ partition.2.keys := by
        have included := workspaceCells_refAt_key_mem_keys _ suffix index
        rw [← split_keys (suffixShapes width) partition.2]
        exact List.mem_append_left _ included
      exact (List.nodup_append.mp keys).2.2 _ literal _ suffixKey)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
