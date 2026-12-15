/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup.Record
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Controlled.OriginalOperator
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Selector.Match
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Unitary.Split
import Lean.Elab.Tactic.Omega

/-! # The actual fixed lookup preserves the complete original stored-table matrix -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable

open Execution Execution.ClassicalWorkspace

noncomputable section

variable {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}

namespace MaskLoad

/-- A protected original caller read survives all actual copy instructions. -/
lemma record_protects {width : Nat} (source : CInputRef ctx (.unsignedWord width))
    (output : Fin width → CWriteRef ctx .bit) {shape : CShape} (observed : CInputRef ctx shape)
    (separate : ∀ index, (output index).key ∉ observed.storageKeys) (store : Store ctx) :
    ((record (oracles := oracles) (services := services) source output store).1.read observed) =
      store.read observed := by
  let valid (_ : Nat) (current : Store ctx) : Prop := current.read observed = store.read observed
  have step (index : Fin width) (current : Store ctx) (keep : valid index.val current) :
      valid (index.val + 1)
        (copyRecord (oracles := oracles) (services := services) source output index current).1 := by
    change (current.applyOp (copyOp source output index)).read observed = store.read observed
    exact (Store.read_applyOp_of_not_mem_storageKeys current (copyOp source output index)
      observed (separate index)).trans keep
  exact Circuit.forRangeStoreRecord_invariant width (copy source output)
    (copyRecord (oracles := oracles) (services := services) source output)
    valid step store rfl

end MaskLoad

namespace FixedLookup

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {addressWidth wordWidth : Nat}
  (onto : Function.Surjective encoding.encode)
  (source : CInputRef ctx (.fixedVector (2 ^ (addressWidth + 1)) (.unsignedWord wordWidth)))
  (frame : SelectorFrame encoding addressWidth) (target : LookupTarget frame wordWidth)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx wordWidth)
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes wordWidth)) (distinct : cells.Distinct)
  (height : Nat) (covered : wordWidth ≤ 2 ^ height)
  (matching : ∀ index, (placement.layout.wire (placement.position index)).identity =
    (physical.toQuantum.wire (target.word.bit index).wire).identity)
  (sourceSeparate : ∀ index, (Gate.ClassicalMask.workspaceBit cells index).key ∉ source.storageKeys)

private lemma leaf_observe
    {shape : CShape} (observed : CInputRef ctx shape)
    (separate : ∀ index, (Gate.ClassicalMask.workspaceBit cells index).key ∉ observed.storageKeys)
    (top : Bool) (label : Fin (2 ^ addressWidth)) (store : Store ctx) :
    (leafRecord (oracles := oracles) (services := services) source frame target physical
      sameWires placement cells distinct height top label store).1.read observed =
        store.read observed := by
  let row := CInputRef.vectorGet source (index top label)
  let copied := (MaskLoad.record (oracles := oracles) (services := services) row
    (Gate.ClassicalMask.workspaceBit cells) store).1
  let selector := frame.stack ⟨addressWidth, by omega⟩
  let outside (bit : Fin wordWidth) := Ne.symm (target.outsideStack bit ⟨addressWidth, by omega⟩)
  change (MaskControlled.centerRecord (oracles := oracles) (services := services)
    physical sameWires cells selector target.word.bit outside false copied).1.read observed = _
  rw [MaskControlled.center_keeps_store (oracles := oracles) (services := services)
    cells target.word copied physical sameWires selector outside false]
  exact MaskLoad.record_protects (oracles := oracles) (services := services) row
    (Gate.ClassicalMask.workspaceBit cells) observed separate store

private lemma half_observe
    {shape : CShape} (observed : CInputRef ctx shape)
    (separate : ∀ index, (Gate.ClassicalMask.workspaceBit cells index).key ∉ observed.storageKeys)
    (top : Bool) (store : Store ctx) :
    (halfRecord (oracles := oracles) (services := services) source frame target physical
      sameWires placement cells distinct height top store).1.read observed = store.read observed :=
  frame.circuitAtRecord_observe physical sameWires _ _ (fun store => store.read observed)
    (leaf_observe source frame target physical sameWires placement cells distinct height observed
      separate top) (originalTrie addressWidth) 0 (by omega) 0 (by omega) store

/-- Only the allocated copy bank is written during the actual complete lookup. -/
lemma record_observe {shape : CShape} (observed : CInputRef ctx shape)
    (separate : ∀ index, (Gate.ClassicalMask.workspaceBit cells index).key ∉ observed.storageKeys)
    (store : Store ctx) :
    (record (oracles := oracles) (services := services) source frame target physical
      sameWires placement cells distinct height store).1.read observed = store.read observed := by
  let lower := halfRecord (oracles := oracles) (services := services) source frame target physical
    sameWires placement cells distinct height false
  let upper := halfRecord (oracles := oracles) (services := services) source frame target physical
    sameWires placement cells distinct height true
  change (upper (lower store).1).1.read observed = store.read observed
  exact (half_observe source frame target physical sameWires placement cells distinct height
    observed separate true (lower store).1).trans
      (half_observe source frame target physical sameWires placement cells distinct height
        observed separate false store)

include onto covered matching sourceSeparate in
private lemma half_operator (top : Bool) (environment : oracles.Interpretation)
    (store : Store ctx) :
    halfOperator (services := services) source frame target physical sameWires placement cells
        distinct height top environment store =
      (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
        (enabledLookupProgram frame physical oracles target (tableValue (store.read source) top)
          (fun _ => true) height)).matrix environment := by
  exact frame.circuitAtOperator_eq_native physical sameWires _ _
    (leafOperator (services := services) source frame target physical sameWires placement cells
      distinct height top environment) (fun store => store.read source)
    (leaf_observe source frame target physical sameWires placement cells distinct height
      source sourceSeparate top)
    (fun label stored => wordMaskProgram physical oracles target.word target.distinct
      (frame.stack ⟨addressWidth, by omega⟩) (fun bit => Ne.symm (target.outsideStack bit _))
      (tableValue stored top label) height)
    environment
    (fun label previous =>
      MaskControlled.fromRowOperator_eq_original (services := services) onto physical sameWires
        placement cells distinct (frame.stack ⟨addressWidth, by omega⟩) target.word
        (fun bit => Ne.symm (target.outsideStack bit _)) matching target.distinct height covered
        environment previous (.vectorGet source (index top label)) sourceSeparate)
    (originalTrie addressWidth) 0 (by omega) 0 (by omega) store

include onto covered matching sourceSeparate in
/-- The complete native fixed lookup equals the original selected split-table matrix. -/
lemma operator_eq_original (environment : oracles.Interpretation) (store : Store ctx) :
    operator (services := services) source frame target physical sameWires placement cells distinct
        height environment store =
      (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
        (splitLookupProgram frame physical oracles target (tableValue (store.read source))
          height)).matrix environment := by
  let afterLower := (halfRecord (oracles := oracles) (services := services) source frame target
    physical sameWires placement cells distinct height false store).1
  let flip := flipProgram (oracles := oracles) frame physical sameWires
  change halfOperator source frame target physical sameWires placement cells distinct height true
      environment afterLower * flip.matrix environment *
        halfOperator source frame target physical sameWires placement cells distinct height false
          environment store * flip.matrix environment = _
  rw [half_operator onto source frame target physical sameWires placement cells distinct height
      covered matching sourceSeparate true environment afterLower,
    half_operator onto source frame target physical sameWires placement cells distinct height
      covered matching sourceSeparate false environment store]
  have kept : afterLower.read source = store.read source :=
    half_observe (oracles := oracles) (services := services) source frame target physical sameWires
      placement cells distinct height source sourceSeparate false store
  rw [kept]
  unfold splitLookupProgram
  simp only [MaskControlled.equalWires_seq_matrix, flip, flipProgram, mul_assoc]

end FixedLookup

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable
