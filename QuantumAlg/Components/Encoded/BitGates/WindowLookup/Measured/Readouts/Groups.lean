/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readouts
import all QuantumAlg.Core.Execution.Store.Ext
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Shared physical result cells in a paid mask -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution
open scoped BigOperators

noncomputable section

local instance : DecidableEq StorageKey := Classical.decEq StorageKey

variable {ctx : RuntimeCtx .quantum} {width : Nat}

/-- The final read of a shared cell gives the same paid mask bit for every wire in its group. -/
lemma resultPackOp_sharedCell (output : Fin width → CWriteRef ctx (.finite 2))
    (mask : CWriteRef ctx (.bits width)) (store : Store ctx) (first second : Fin width)
    (same : (output first).key = (output second).key) :
    let packed := store.applyOp (resultPackOp output mask)
    ((packed.read (.storage mask.toCStorageRef)).bitGet first).toBool =
      ((packed.read (.storage mask.toCStorageRef)).bitGet second).toBool := by
  have cell : (output first).toCStorageRef = (output second).toCStorageRef :=
    CStorageRef.storageRef_eq_of_key _ _ same
  calc
    _ = decide (((store.applyOp (resultPackOp output mask)).read
        (.storage (output first).toCStorageRef)).toFin = 1) :=
      resultPackOp_bit output mask store first
    _ = decide (((store.applyOp (resultPackOp output mask)).read
        (.storage (output second).toCStorageRef)).toFin = 1) := by rw [cell]
    _ = _ := (resultPackOp_bit output mask store second).symm


/-- The genuine output addresses form the finite set of physically shared selectors. -/
def resultCellKeys (output : Fin width → CWriteRef ctx (.finite 2)) : Finset StorageKey :=
  Finset.univ.image fun index => (output index).key

/-- All target positions routed to one actual retained measurement cell. -/
def resultCellIndices (output : Fin width → CWriteRef ctx (.finite 2)) (key : StorageKey) :
    Finset (Fin width) :=
  Finset.univ.filter fun index => (output index).key = key

/-- Every physical target occurs exactly at the address written by its readout. -/
lemma mem_resultCellIndices (output : Fin width → CWriteRef ctx (.finite 2))
    (key : StorageKey) (index : Fin width) :
    index ∈ resultCellIndices output key ↔ (output index).key = key := by
  simp [resultCellIndices]

/-- Separate cells govern disjoint groups of original target positions. -/
lemma resultCellIndices_disjoint (output : Fin width → CWriteRef ctx (.finite 2))
    {first second : StorageKey} (different : first ≠ second) :
    Disjoint (resultCellIndices output first) (resultCellIndices output second) := by
  apply Finset.disjoint_left.mpr
  intro index inFirst inSecond
  have firstAddress := (mem_resultCellIndices output first index).mp inFirst
  have secondAddress := (mem_resultCellIndices output second index).mp inSecond
  exact different (firstAddress.symm.trans secondAddress)

/-- Selecting all groups charges exactly one X target for every original wire. -/
lemma resultCellIndices_total (output : Fin width → CWriteRef ctx (.finite 2)) :
    ∑ key ∈ resultCellKeys output, (resultCellIndices output key).card = width := by
  symm
  simpa only [resultCellKeys, resultCellIndices, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin width)))
      (f := fun index => (output index).key)
      (t := resultCellKeys output) (fun index inAll => Finset.mem_image_of_mem _ inAll))

end

end QuantumAlg.EncodedBit.WindowLookup
