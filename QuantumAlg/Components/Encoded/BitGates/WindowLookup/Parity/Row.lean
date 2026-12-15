/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Parity.Semantics
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.WholeRow.ParityVector
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Parity.Resources
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Phase.Word
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Circuit
import all QuantumAlg.Util.FinPow.BinaryBasis

/-!
# Paid row parity followed by its actual stored-mask phase

Each low-address column computes the measured-mask dot product using the
actual native XOR fold in a supplied classical parity cell. The structural
reads select the physical phase from those computed cells.
The same classical cells may be reused by the next high-address row.
-/

namespace QuantumAlg.EncodedBit.WindowLookup.MaskParity

open Execution

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  {wordWidth columns : Nat}

/-- Structural reads of precisely the measured positions selected by one static table word. -/
def selectedInputs (measured : CInputRef ctx (.bits wordWidth))
    (constant : Fin (2 ^ wordWidth)) : List (CInputRef ctx .bit) :=
  (Word.constantOneIndices constant).map fun index => .bitsGet measured index

/-- Each selected low-address column computes parity in its actual supplied writable cell. -/
def rowProgram (measured : CInputRef ctx (.bits wordWidth))
    (parity : Fin columns → CWriteRef ctx .bit)
    (table : Fin columns → Fin (2 ^ wordWidth)) : List (Fin columns) →
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx false
  | [] => .id (model := .quantum AlgorithmGate.model oracles BitWord.model services) ctx
  | index :: rest => (program (parity index) (selectedInputs measured (table index))).seq
      (rowProgram measured parity table rest)

/-- The actual parity cells, in the same original low-address index order. -/
def rowInput (parity : Fin columns → CWriteRef ctx .bit) :
    CInputRef ctx (.fixedVector columns .bit) :=
  .fixedVector fun index => .storage (parity index).toCStorageRef

/-- Decode only the branch's actual stored bit vector, least significant position first. -/
def storedConstant (value : CShape.Value (.fixedVector columns .bit)) : Fin (2 ^ columns) :=
  ⟨Nat.ofBits (fun index : Fin columns => (value.get index).toBool), Nat.ofBits_lt_two_pow _⟩

/-- Every selected physical target position uses its corresponding actual stored parity bit. -/
lemma storedConstant_testBit (value : CShape.Value (.fixedVector columns .bit))
    (index : Fin columns) :
    (storedConstant value).val.testBit index.val = (value.get index).toBool := by
  exact Nat.testBit_ofBits_lt _ index.val index.isLt

/-- Run all paid row parity instructions, then read their actual results for physical feedback. -/
def rowCircuit (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (measured : CInputRef ctx (.bits wordWidth))
    (parity : Fin columns → CWriteRef ctx .bit)
    (table : Fin columns → Fin (2 ^ wordWidth))
    (target : Word encoding columns)
    (distinct : Function.Injective (fun index => (target.bit index).wire))
    (selector : EncodedBit encoding)
    (outside : ∀ index, selector.wire ≠ (target.bit index).wire) (height : Nat) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx false :=
  (rowProgram measured parity table (List.ofFn fun index : Fin columns => index)).seq
    (RuntimeTable.ParityVector.code (rowInput parity) target distinct selector outside
      physical sameWires height)

section

variable (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (measured : CInputRef ctx (.bits wordWidth)) (parity : Fin columns → CWriteRef ctx .bit)
  (table : Fin columns → Fin (2 ^ wordWidth)) (target : Word encoding columns)
  (distinct : Function.Injective (fun index => (target.bit index).wire))
  (selector : EncodedBit encoding)
  (outside : ∀ index, selector.wire ≠ (target.bit index).wire) (height : Nat)

local notation "body" => rowCircuit (oracles := oracles) (services := services)
  physical sameWires measured parity table target distinct selector outside height

private def parityPath (path : (body).Path) :
    (rowProgram (oracles := oracles) (services := services) measured parity table
      (List.ofFn fun index : Fin columns => index)).Path := by
  dsimp only [rowCircuit, Circuit.Path] at path
  exact path.1

/-- Every branch path determines one bounded parity word for the complete native phase. -/
def phaseWord (path : (body).Path) : Fin (2 ^ columns) := by
  dsimp only [rowCircuit, Circuit.Path] at path
  exact RuntimeTable.ParityVector.pathWord (rowInput parity) target distinct selector outside
    physical sameWires height path.2

private abbrev placedPhase (path : (body).Path) :
    UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout :=
  unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
    (wordMaskParityPhaseProgram physical oracles target distinct selector outside
      (phaseWord (oracles := oracles) (services := services)
        physical sameWires measured parity table target distinct selector outside height path)
      height)

/-- Paid row events precede exactly the original phase selected along the same path. -/
lemma rowCircuit_eventTrace (path : (body).Path) :
    (body).eventTrace path =
      ((rowProgram (oracles := oracles) (services := services) measured parity table
        (List.ofFn fun index : Fin columns => index)).eventTrace (parityPath
          physical sameWires measured parity table target distinct selector outside height path)) ++
      (placedPhase (oracles := oracles) (services := services)
        physical sameWires measured parity table target distinct selector outside height
        path).eventTrace BitWord.model services := by
  dsimp only [rowCircuit, Circuit.Path] at path
  change _ ++ (RuntimeTable.ParityVector.code (rowInput parity) target distinct selector outside
    physical sameWires height).eventTrace path.2 = _
  rw [RuntimeTable.ParityVector.eventTrace_original,
    RuntimeTable.ParityVector.nativeArm, unitaryOfEqualWires_trace]
  rfl

/-- The original phase dependency expression follows all paid parity instructions. -/
lemma rowCircuit_eventDepth (path : (body).Path) :
    (body).eventDepth path =
      .seq ((rowProgram (oracles := oracles) (services := services) measured parity table
        (List.ofFn fun index : Fin columns => index)).eventDepth (parityPath
          physical sameWires measured parity table target distinct selector outside height path))
      ((placedPhase (oracles := oracles) (services := services)
        physical sameWires measured parity table target distinct selector outside height
        path).eventDepth BitWord.model services) := by
  dsimp only [rowCircuit, Circuit.Path] at path
  change DepthExpr.seq _ ((RuntimeTable.ParityVector.code (rowInput parity)
    target distinct selector outside
    physical sameWires height).eventDepth path.2) = _
  rw [RuntimeTable.ParityVector.eventDepth_original,
    RuntimeTable.ParityVector.nativeArm, unitaryOfEqualWires_depth]
  rfl

end

/-- Each actual classical row stage retains all native XOR outcomes and intermediate Stores. -/
def rowRecord (measured : CInputRef ctx (.bits wordWidth))
    (parity : Fin columns → CWriteRef ctx .bit)
    (table : Fin columns → Fin (2 ^ wordWidth)) : (indices : List (Fin columns)) →
    Store ctx → Store ctx × (rowProgram (oracles := oracles) (services := services)
      measured parity table indices).Path
  | [], store => (store, ())
  | index :: rest, store => Circuit.sequenceStoreRecord
      (program (parity index) (selectedInputs measured (table index)))
      (rowProgram measured parity table rest)
      (record (parity index) (selectedInputs measured (table index)))
      (rowRecord measured parity table rest) store

/-- The row's real finite record preserves arbitrary incoming Store/history/reference blocks. -/
lemma rowProgram_execute (measured : CInputRef ctx (.bits wordWidth))
    (parity : Fin columns → CWriteRef ctx .bit)
    (table : Fin columns → Fin (2 ^ wordWidth)) (indices : List (Fin columns))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (rowProgram measured parity table indices).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := rowRecord (oracles := oracles) (services := services)
          measured parity table indices entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  induction indices generalizing Reference History with
  | nil =>
      exact (Circuit.execute_id_mapClassical environment Reference state).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)
  | cons index rest ih =>
      exact Circuit.execute_sequenceStoreRecord _ _ environment
        (record (parity index) (selectedInputs measured (table index)))
        (rowRecord measured parity table rest)
        (program_execute (parity index) (selectedInputs measured (table index)) environment)
        (fun reference history _ current => ih reference current) Reference state

end

end QuantumAlg.EncodedBit.WindowLookup.MaskParity
