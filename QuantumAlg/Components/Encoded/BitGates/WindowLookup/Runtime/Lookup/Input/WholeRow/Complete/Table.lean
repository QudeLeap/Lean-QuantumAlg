/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.WholeRow.Complete
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.WholeRow.Complete.Record
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.WholeRow.HalfRecord
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.WholeRow.Selected
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.WholeRow.Table.Path
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.WholeRow.Table.Record
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Circuit.Semantics
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Full
import Lean.Elab.Tactic.Omega

/-! # Both actual chronological halves reproduce the same original table -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WholeLookup

open Execution

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {addressWidth wordWidth : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  (source : CInputRef ctx (.fixedVector (2 ^ (addressWidth + 1)) (.unsignedWord wordWidth)))
  (frame : SelectorFrame encoding addressWidth) (target : LookupTarget frame wordWidth)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) (height : Nat)

private lemma restored_half_table (top : Bool) (tree : SelectorTrie addressWidth)
    (complete : tree = SelectorTrie.full addressWidth) (store : Store ctx)
    (address : Fin (2 ^ addressWidth)) :
    let callback := rows (oracles := oracles) (services := services)
      source frame target physical sameWires height top
    let readback := rowRecord (oracles := oracles) (services := services)
      source frame target physical sameWires height top
    let word := fun index => WholeRow.pathWord source frame target physical sameWires
      top index height
    frame.pathTableAt physical sameWires callback word 0 tree 0 (by omega) 0 (by omega)
      (frame.circuitAtRecord physical sameWires callback readback tree 0 (by omega) 0
        (by omega) store).2 address = tableValue (store.read source) top address := by
  subst tree
  exact frame.pathTableAt_record_full physical sameWires _ _ _ 0
    (fun store index => tableValue (store.read source) top index)
    (fun index => WholeRow.returned_store source frame target physical sameWires top index height)
    (fun index => WholeRow.pathWord_record source frame target physical sameWires top index height)
    addressWidth 0 (by omega) 0 (by omega) store address (Nat.zero_le _) (by
      simpa only [Nat.zero_add] using address.isLt)

private lemma halfTable_record (top : Bool) (store : Store ctx) (address : Fin (2 ^ addressWidth)) :
    halfTable source frame target physical sameWires height top
      (halfRecord (oracles := oracles) (services := services)
        source frame target physical sameWires height top store).2 address =
      tableValue (store.read source) top address :=
  restored_half_table (oracles := oracles) (services := services) source frame target physical
    sameWires height top _ (SelectorTrie.prune_true addressWidth) store address

/-- The physical path decodes exactly the complete table read from the original Store. -/
lemma pathTable_record (store : Store ctx) (top : Bool) (address : Fin (2 ^ addressWidth)) :
    pathTable source frame target physical sameWires height
      (record (oracles := oracles) (services := services)
        source frame target physical sameWires height store).2 top address =
      tableValue (store.read source) top address := by
  cases top
  · change halfTable source frame target physical sameWires height false
      (halfRecord source frame target physical sameWires height false store).2 address = _
    exact halfTable_record source frame target physical sameWires height false store address
  · let afterLeft := (halfRecord (oracles := oracles) (services := services)
      source frame target physical sameWires height false store).1
    change halfTable source frame target physical sameWires height true
      (halfRecord source frame target physical sameWires height true afterLeft).2 address = _
    have kept := half_kept (oracles := oracles) (services := services)
      source frame target physical sameWires height false store
    change afterLeft = store at kept
    rw [kept]
    exact halfTable_record source frame target physical sameWires height true store address

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WholeLookup
