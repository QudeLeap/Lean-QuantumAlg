/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.WholeRow.Path
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.WholeRow.Path.Decode
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.Adjacent
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.Pivot
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Word
import all QuantumAlg.Util.FinPow.BinaryBasis

/-! # One structural decision selects the complete original row conjugation -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WholeRow

open Execution

noncomputable section

/-- Decode the bounded literal determined by an actual stored branch label. -/
def literalWord {width : Nat} (active : List (Fin width)) : Fin (2 ^ width) :=
  ⟨Nat.ofBits (fun i => decide (i ∈ active)), Nat.ofBits_lt_two_pow _⟩

lemma literalWord_original {width : Nat} (word : Fin (2 ^ width)) :
    literalWord (Word.constantOneIndices word) = word := by
  apply Fin.ext
  change Nat.ofBits (fun i => decide (i ∈ Word.constantOneIndices word)) = word.val
  have bit : (fun i : Fin width => decide (i ∈ Word.constantOneIndices word)) =
      (fun i => word.val.testBit i.val) := by
    funext index
    exact (Bool.decide_congr (Word.mem_constantOneIndices word index)).trans
      (Bool.decide_coe (word.val.testBit index.val))
  rw [bit, Nat.ofBits_testBit, Nat.mod_eq_of_lt word.isLt]

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {addressWidth wordWidth : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  (source : CInputRef ctx (.fixedVector (2 ^ (addressWidth + 1)) (.unsignedWord wordWidth)))
  (frame : SelectorFrame encoding addressWidth) (target : LookupTarget frame wordWidth)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (top : Bool) (address : Fin (2 ^ addressWidth)) (height : Nat)

private abbrev Model :=
  ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model services

private abbrev allBits (width : Nat) : ActivePrefixTree width :=
  ActivePrefixTree.scan (List.ofFn id) width []

def nativeArm (word : Fin (2 ^ wordWidth)) :
    UnitaryCircuit AlgorithmGate.model oracles physical.toQuantum :=
  wordMaskProgram physical oracles target.word target.distinct (StructuralPivot.control frame)
    (StructuralPivot.control_outside frame target) word height

def originalArm (word : Fin (2 ^ wordWidth)) :
    UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout :=
  unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
    (nativeArm frame target physical height word)

private abbrev arm (label : List (Fin wordWidth)) :
    UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout :=
  originalArm frame target physical sameWires height (literalWord label)

/-- The actual row keeps its original bound and uses every native gate in its one selected word. -/
def code : Circuit (Model (oracles := oracles) (services := services)) ctx ctx false :=
  (allBits wordWidth).code (StructuralPivot.flags source top address)
    (arm frame target physical sameWires height)

def record (store : Store ctx) :
    Store ctx × (code (oracles := oracles) (services := services)
      source frame target physical sameWires top address height).Path :=
  (allBits wordWidth).record (StructuralPivot.flags source top address)
    (arm frame target physical sameWires height) store

/-- The one actual bit decision per row determines one input word for the full conjugation. -/
def pathWord (path : (code (oracles := oracles) (services := services)
    source frame target physical sameWires top address height).Path) : Fin (2 ^ wordWidth) :=
  literalWord ((allBits wordWidth).pathLabel (StructuralPivot.flags source top address)
    (arm frame target physical sameWires height) path)

private lemma selected_literal (store : Store ctx) :
    literalWord ((allBits wordWidth).selected
        (fun bit => (store.read (StructuralPivot.flags source top address bit)).toBool)) =
      tableValue (store.read source) top address := by
  rw [allBits, ActivePrefixTree.selected_scan, List.nil_append]
  have active :
      (List.ofFn id : List (Fin wordWidth)).filter
          (fun bit => (store.read (StructuralPivot.flags source top address bit)).toBool) =
        Word.constantOneIndices (tableValue (store.read source) top address) :=
    StructuralAdjacent.active_positions source top address store
  rw [active, List.take_of_length_le (Word.constantOneIndices_length_le _), literalWord_original]

lemma pathWord_record (store : Store ctx) :
    pathWord source frame target physical sameWires top address height
        (record (oracles := oracles) (services := services)
          source frame target physical sameWires top address height store).2 =
      tableValue (store.read source) top address := by
  unfold pathWord record
  rw [ActivePrefixTree.pathLabel_record]
  exact selected_literal source top address store

/-- Arbitrary syntactic paths share the same input word for all three unitary parts. -/
lemma eventTrace_original (path : (code (oracles := oracles) (services := services)
    source frame target physical sameWires top address height).Path) :
    (code source frame target physical sameWires top address height).eventTrace path =
      (originalArm frame target physical sameWires height
        (pathWord source frame target physical sameWires top address height path)).eventTrace
        BitWord.model services :=
  ActivePrefixTree.eventTrace_pathLabel _ _ _ path

lemma eventDepth_original (path : (code (oracles := oracles) (services := services)
    source frame target physical sameWires top address height).Path) :
    (code source frame target physical sameWires top address height).eventDepth path =
      (originalArm frame target physical sameWires height
        (pathWord source frame target physical sameWires top address height path)).eventDepth
        BitWord.model services :=
  ActivePrefixTree.eventDepth_pathLabel _ _ _ path

lemma returned_store (store : Store ctx) :
    (record (oracles := oracles) (services := services)
      source frame target physical sameWires top address height store).1 = store :=
  ActivePrefixTree.record_store _ _ _ store

lemma execute_original
    (environment : (Model (oracles := oracles) (services := services)).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord
      (code source frame target physical sameWires top address height)
      (record source frame target physical sameWires top address height)
      (fun store => (originalArm frame target physical sameWires height
        (tableValue (store.read source) top address)).matrix environment.quantum)
      environment Reference state := by
  have same := funext (fun store => congrArg
    (fun word => (originalArm frame target physical sameWires height word).matrix
      environment.quantum) (selected_literal source top address store))
  rw [← same]
  exact ActivePrefixTree.execute_record _ _ _ environment Reference state

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WholeRow
