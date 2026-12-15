/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Parity.Row.Values
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Semantics
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Row.Program
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Row.Store
import all QuantumAlg.Core.Execution.Store

/-! # Store projection of the chronological row record -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeRow

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  {wordWidth columns : Nat}
  (measured : CInputRef ctx (.bits wordWidth)) (parity : Fin columns → CWriteRef ctx .bit)
  (temporary : CWriteRef ctx .bit) (table : Fin columns → CInputRef ctx (.unsignedWord wordWidth))

/-- The chronological row record returns the original Store after all actual writes. -/
def programRowStore (indices : List (Fin columns)) (store : Store ctx) : Store ctx :=
  (rowRecord (oracles := oracles) (services := services)
    measured parity temporary table indices store).1

/-- A paid column's returned Store supplies the next chronological row stage. -/
lemma programRowStore_cons (index : Fin columns) (rest : List (Fin columns))
    (store : Store ctx) :
    programRowStore (oracles := oracles) (services := services)
      measured parity temporary table (index :: rest) store =
      programRowStore (oracles := oracles) (services := services)
        measured parity temporary table rest
        (RuntimeParity.record (oracles := oracles) (services := services)
          (parity index) temporary (RuntimeParity.inputs (table index) measured) store).1 := rfl

/-- The chronological row Store preserves every read disjoint from its writes. -/
lemma programRowStore_read_other (indices : List (Fin columns)) {shape : CShape}
    (observed : CInputRef ctx shape)
    (freeParity : ∀ index ∈ indices, (parity index).key ∉ observed.storageKeys)
    (freeTemporary : temporary.key ∉ observed.storageKeys) (store : Store ctx) :
    (programRowStore (oracles := oracles) (services := services)
      measured parity temporary table indices store).read observed = store.read observed :=
  rowRecord_read_other (oracles := oracles) (services := services)
    measured parity temporary table indices observed freeParity freeTemporary store

/-- The chronological row Store contains precisely the original table's selected mask. -/
lemma programRowStore_storedConstant
    (distinct : Function.Injective (fun index => (parity index).key))
    (temporaryDifferent : ∀ index, (parity index).key ≠ temporary.key)
    (maskFree : ∀ index, (parity index).key ∉ measured.storageKeys)
    (temporaryMaskFree : temporary.key ∉ measured.storageKeys)
    (tableFree : ∀ index column, (parity index).key ∉ (table column).storageKeys)
    (temporaryTableFree : ∀ column, temporary.key ∉ (table column).storageKeys)
    (store : Store ctx) :
    MaskParity.storedConstant ((programRowStore (oracles := oracles) (services := services)
      measured parity temporary table (List.ofFn fun index : Fin columns => index)
        store).read (MaskParity.rowInput parity)) =
      MaskParity.rowConstant (readTable table store) (store.read measured) :=
  storedRowConstant_eq (oracles := oracles) (services := services)
    measured parity temporary distinct temporaryDifferent maskFree temporaryMaskFree table
    tableFree temporaryTableFree store

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeRow
