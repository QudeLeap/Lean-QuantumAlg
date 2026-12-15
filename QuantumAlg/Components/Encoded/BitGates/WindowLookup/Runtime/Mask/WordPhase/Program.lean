/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Word.Row
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.PhaseRow.OriginalReadout
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup.Record
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.WordPhase.Transport

/-! # The original controlled phase after the paid word-parity row -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WordPhase

open Execution ClassicalWorkspace Gate.ClassicalMask RuntimeParity.Word

noncomputable section

variable {extra : Nat} {Data : Type} {encoding : BinaryLabelEncoding Data} {columns : Nat}
  {outer inner : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (regs : Registers extra inner) (lift : Transport outer inner)
  (physical : QubitLayout encoding.width)
  (wires : physical.toQuantum.wires = inner.quantumLayout.wires)
  (placement : OwnedTarget inner columns)
  (cells : Cells outer (copyShapes columns)) (distinct : cells.Distinct)
  (temporary : CWriteRef outer .bit)
  (table : Fin columns → CInputRef outer (.unsignedWord (extra + 3)))
  (selector : EncodedBit encoding) (target : EncodedBit.Word encoding columns)
  (outside : ∀ index, selector.wire ≠ (target.bit index).wire) (height : Nat)

def compute : Block inner .empty services :=
  regs.row (fun i => lift.liftWrite (workspaceBit cells i)) (lift.liftWrite temporary)
    (fun i => lift.liftInput (table i)) (List.ofFn id)

private def phase : Circuit (Model .empty services) inner inner false :=
  MaskControlled.controlled physical wires placement (transportCells lift cells)
    (workspaceCells_transportCells_distinct lift cells distinct)
    selector target.bit outside height true

/-- Only the classical computation changes. The controlled gates still use the caller's bits. -/
def code : Circuit (Model .empty services) inner inner false :=
  (compute regs lift cells temporary table).code.seq
    (phase lift physical wires placement cells distinct selector target outside height)

def law : FixedLookup.RecordedLookup (oracles := .empty) (services := services)
    (code regs lift physical wires placement cells distinct temporary table selector target
      outside height) :=
  let paid := compute (services := services) regs lift cells temporary table
  let mask := transportCells lift cells
  let separate := workspaceCells_transportCells_distinct lift cells distinct
  let correction := phase (services := services) lift physical wires placement cells distinct
    selector target outside height
  let actual := MaskControlled.record (oracles := .empty) (services := services)
    physical wires placement mask separate selector target.bit outside height true
  let selected := MaskControlled.operator (oracles := .empty) (services := services)
    physical wires placement mask separate selector target.bit outside height true
  { record := Circuit.sequenceStoreRecord paid.code correction paid.record actual
    operator := fun environment store => selected environment (paid.record store).1
    executes := fun environment =>
      FixedPhaseRow.execute_classical_then_unitary paid.code correction paid.record actual
        (selected environment.quantum) environment (paid.executes environment)
        (MaskControlled.execute_record physical wires placement mask separate selector target.bit
          outside height true environment) }

lemma law_store (store : Store inner) :
    ((law (services := services) regs lift physical wires placement cells distinct temporary
      table selector target outside height).record store).1 =
      ((compute (services := services) regs lift cells temporary table).record store).1 := by
  let after := ((compute (services := services) regs lift cells temporary table).record store).1
  exact MaskControlled.center_keeps_store (oracles := .empty) (services := services)
    (transportCells lift cells) target after physical wires selector outside true

variable (sameWires : physical.toQuantum.wires = outer.quantumLayout.wires)
  (same : outer.quantumWires = inner.quantumWires)
  (placed : OwnedTarget outer columns) (extension : WorkspacePrefix outer inner)
  {caller : Store outer} {store : Store inner} {measured : CInputRef outer (.bits (extra + 3))}
  (agree : regs.Agreement lift measured caller store) (fresh : regs.Fresh lift)

include agree fresh in
lemma law_agrees :
    regs.Agreement lift measured
      (FixedPhaseRow.record (oracles := .empty) (services := services) physical sameWires placed
        cells distinct measured temporary table selector target outside height caller).1
      ((law (services := services) regs lift physical wires placement cells distinct temporary
        table selector target outside height).record store).1 := by
  rw [law_store, FixedPhaseRow.fixed_row_store_matches_original]
  exact agree.row (oracles := .empty) (services := services) fresh (workspaceBit cells)
    temporary table (List.ofFn id)

include agree fresh in
/-- The original measured feedback matrix is retained on every caller and inner store pair. -/
lemma law_operator (onto : Function.Surjective encoding.encode)
    (matching : ∀ index, (placed.layout.wire (placed.position index)).identity =
      (physical.toQuantum.wire (target.bit index).wire).identity)
    (unique : Function.Injective (fun index => (target.bit index).wire))
    (covered : columns ≤ 2 ^ height) (environment : OracleModel.empty.Interpretation) :
    (law (services := services) regs lift physical
      (sameWires.trans (quantumLayout_wires_of_quantumWires same)) (placed.underPrefix extension)
      cells distinct temporary table selector target outside height).operator environment store =
    cast (congrArg UnitaryOperator (register_eq_of_quantumWires same))
      (FixedPhaseRow.operator (services := services) physical sameWires placed cells distinct
        measured temporary table selector target outside height environment caller) := by
  have paid := agree.row (oracles := .empty) (services := services) fresh (workspaceBit cells)
    temporary table (List.ofFn id)
  exact transported_operator (oracles := .empty) (services := services) lift cells onto physical
    sameWires same placed extension distinct selector target outside matching unique height
    covered environment paid.reads

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WordPhase
