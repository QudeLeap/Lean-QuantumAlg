/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.WholeRow.Complete
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.WholeRow.HalfRecord
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Controlled.Transport
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup.Record
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Pair
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Circuit
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Unitary.Split

/-! # The original complete selector preserves Store through its two physical halves -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WholeLookup

open Execution

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {addressWidth wordWidth : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  (source : CInputRef ctx (.fixedVector (2 ^ (addressWidth + 1)) (.unsignedWord wordWidth)))
  (frame : SelectorFrame encoding addressWidth) (target : LookupTarget frame wordWidth)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) (height : Nat)

private abbrev placedTopX : UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout :=
  unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires (topX frame physical)

private def flip :
    FixedLookup.RecordedLookup (oracles := oracles) (services := services)
      (SelectorFrame.placedCircuit physical sameWires (topX frame physical)) where
  record := fun store => (store, MaskPair.unitPath (placedTopX frame physical sameWires))
  operator := fun environment _ => (placedTopX frame physical sameWires).matrix environment
  executes := fun environment Reference {_} _ state =>
    MaskPair.unitary_execute environment (placedTopX frame physical sameWires) Reference state

private def recordedHalf (top : Bool) :
    FixedLookup.RecordedLookup (oracles := oracles) (services := services)
      (half source frame target physical sameWires height top) where
  record := halfRecord source frame target physical sameWires height top
  operator := halfOperator source frame target physical sameWires height top
  executes := half_execute source frame target physical sameWires height top

private def recorded :
    FixedLookup.RecordedLookup (oracles := oracles) (services := services)
      (code source frame target physical sameWires height) :=
  let top := flip frame physical sameWires
  let left := recordedHalf source frame target physical sameWires height false
  let right := recordedHalf source frame target physical sameWires height true
  top.seq (left.seq (top.seq right))

/-- The actual top gates and original halves return their complete chronological path. -/
def record (store : Store ctx) :
    Store ctx × (code (oracles := oracles) (services := services)
      source frame target physical sameWires height).Path :=
  (recorded (oracles := oracles) (services := services)
    source frame target physical sameWires height).record store

lemma returned_store (store : Store ctx) :
    (record (oracles := oracles) (services := services)
      source frame target physical sameWires height store).1 = store := by
  simp only [record, recorded, FixedLookup.RecordedLookup.seq, Circuit.sequenceStoreRecord,
    flip, recordedHalf, half_kept]

private lemma record_operator (environment : oracles.Interpretation) (store : Store ctx) :
    (recorded (services := services) source frame target physical sameWires height).operator
      environment store =
    (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
      (splitLookupProgram frame physical oracles target (tableValue (store.read source))
        height)).matrix environment := by
  simp only [recorded, FixedLookup.RecordedLookup.seq, flip, recordedHalf, half_kept,
    halfOperator, splitLookupProgram, MaskControlled.equalWires_seq_matrix, placedTopX, topX]

/-- The original fixed-vector-selected matrix acts on arbitrary Reference and prior History. -/
lemma execute_original
    (environment : (Model (oracles := oracles) (services := services)).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (code source frame target physical sameWires height)
      (record source frame target physical sameWires height)
      (fun store => (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
        (splitLookupProgram frame physical oracles target (tableValue (store.read source))
          height)).matrix environment.quantum) environment Reference state := by
  have actual := (recorded (oracles := oracles) (services := services)
    source frame target physical sameWires height).executes environment Reference state
  have operators := funext (record_operator (services := services)
    source frame target physical sameWires height environment.quantum)
  rw [operators] at actual
  exact actual

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WholeLookup
