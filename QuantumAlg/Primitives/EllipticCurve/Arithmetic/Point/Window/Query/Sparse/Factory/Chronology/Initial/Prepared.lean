/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Initial
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Operands

/-! # One actual prepared state supplies every original chronological row -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace Query.Sparse.Sequence Query.Sparse.Source.PreparedReset
open Window.Source Query.Sparse.Sequence.BankScopeProgramData
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma read_support_congr {ctx : RuntimeCtx .quantum} {R : Register}
    {History : Type} [Fintype History] {shape : CShape}
    {first second : CInputRef ctx shape} {valid next : shape.Value → Prop}
    {state : State ctx R History}
    (sameRead : first = second) (sameProperty : valid = next)
    (supported : ReadSupport state first valid) : ReadSupport state second next := by
  cases sameRead
  cases sameProperty
  exact supported

private lemma paid_single_row_reads {base : RuntimeCtx .quantum} {capacity scalarWidth bases : Nat}
    (empty : base.quantumWires = []) {services : ClassicalOracleModel}
    (witness : Input.Witness capacity scalarWidth)
    (input : CInputRef base (Input.shape capacity scalarWidth))
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (valid : PositiveReadDomain state input (Input.valid witness))
    (large : FirstWindowLargeOrder witness) (second : Bool) (row : Fin (bases + 1)) :
    ReadSupport
      ((Factory.Prepared.code base capacity scalarWidth bases empty services input).execute
        environment Reference state)
      (divisionInputs (Factory.Prepared.tableFrame base capacity scalarWidth bases empty)
        (Factory.Prepared.offsetRead base capacity scalarWidth bases empty)
        (signedRowIndex second row))
      (divisionInputDomain witness (signedRowPoint witness second row)) :=
  factory_division_input_domain base capacity scalarWidth bases empty services witness input
    environment Reference state valid large second row

private abbrev RetainedDivisionReadEq {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low ctx) (bits : Nat)
    (offset : CInputRef ctx (PointEquality.RawPointShape capacity)) : Prop :=
  let count := Nat.add (Nat.mul 2 bits) 1
  let kept := retainWindowBankData bank bits
  MeasurementCells.liftInput 2 (divisionInputs bank.frame offset bank.row) count =
    divisionInputs kept.frame (MeasurementCells.liftInput 2 offset count) kept.row

private lemma retained_division_ref {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low ctx) (bits : Nat)
    (offset : CInputRef ctx (PointEquality.RawPointShape capacity)) :
    RetainedDivisionReadEq bank bits offset := by
  delta RetainedDivisionReadEq
  intro count kept
  let lift := windowResultTransport ctx count
  let read := divisionInputs bank.frame offset bank.row
  have matched := retained_transport_lifts offset count
  have replacing := congrArg
    (fun observed => divisionInputs (bank.frame.transport lift) observed bank.row) matched
  exact (retained_transport_lifts read count).symm.trans
    ((divisionInputs_liftInput bank.frame lift offset bank.row).trans replacing)

variable
  (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (position : ChronologicalPosition scalarWidth)

private abbrev originalDivisionRead :=
  let bank := leftBank base capacity scalarWidth empty params within odd nontrivial position
  divisionInputs bank.frame (originalStoredOffset base capacity scalarWidth empty) bank.row

private abbrev chronologicalDivisionRead :=
  let bank := currentBank base capacity scalarWidth empty params within odd nontrivial position
  divisionInputs bank.frame (retainedStoredOffset base capacity scalarWidth empty) bank.row

private lemma original_division_read_eq_paid :
    originalDivisionRead base capacity scalarWidth empty params within odd nontrivial position =
      divisionInputs
        (Factory.Prepared.tableFrame base capacity scalarWidth
          (SmallOrder.Preparation.windowBaseCount scalarWidth) empty)
        (originalStoredOffset base capacity scalarWidth empty)
        (originalWindowTableRow (@sparseIndex scalarWidth position)) := rfl

private lemma chronological_division_read_lifted :
    RetainedDivisionReadEq
      (leftBank base capacity scalarWidth empty params within odd nontrivial position)
      (Nat.add scalarWidth 4) (originalStoredOffset base capacity scalarWidth empty) :=
  retained_division_ref
    (leftBank base capacity scalarWidth empty params within odd nontrivial position)
    (Nat.add scalarWidth 4) (originalStoredOffset base capacity scalarWidth empty)

variable (services : ClassicalOracleModel)
  (input : CInputRef base (Input.shape capacity scalarWidth))
  (environment : (Call.Control.model services).Environment) (Reference : Register)
  {History : Type} [historyFinite : Fintype History]
  (state : State base Reference (services.HiddenState × History))
  (witness : Input.Witness capacity scalarWidth)

attribute [local irreducible] SmallOrder.Preparation.windowBaseCount Factory.Prepared.code
  Factory.Prepared.tableFrame Factory.Prepared.offsetRead

private def chronologicalSecond {scalarWidth : Nat}
    (position : ChronologicalPosition scalarWidth) : Bool :=
  let index := @sparseIndex scalarWidth position
  Bool.not (Nat.beq (@Fin.val 2 index.stream) Nat.zero)

private def chronologicalTableIndex {scalarWidth : Nat}
    (position : ChronologicalPosition scalarWidth) :=
  let indexed : Sampling.WindowIndex (Nat.add scalarWidth 4) :=
    chronologicalStep (scalarWidth := scalarWidth) position
  @originalWindowTableIndex scalarWidth indexed

private lemma original_division_read_eq_selected_row :
    originalDivisionRead base capacity scalarWidth empty params within odd nontrivial position =
      divisionInputs
        (Factory.Prepared.tableFrame base capacity scalarWidth
          (SmallOrder.Preparation.windowBaseCount scalarWidth) empty)
        (originalStoredOffset base capacity scalarWidth empty)
        (signedRowIndex (@chronologicalSecond scalarWidth position)
          (@chronologicalTableIndex scalarWidth position)) := by
  have same := original_division_read_eq_paid base capacity scalarWidth empty params within odd
    nontrivial position
  exact same

private lemma chronological_division_domain_eq_selected_row :
    chronologicalDivisionDomain position witness =
      divisionInputDomain witness (signedRowPoint witness (@chronologicalSecond scalarWidth
        position) (@chronologicalTableIndex scalarWidth position)) :=
  rfl

private def PreparedChronologicalReady : Prop :=
  ReadSupport (paidPreparedState base capacity scalarWidth empty services input environment
    Reference state)
    (originalDivisionRead base capacity scalarWidth empty params within odd nontrivial position)
    (chronologicalDivisionDomain position witness)

private lemma prepared_chronological_division_reads
    (valid : PositiveReadDomain state input (Input.valid witness))
    (large : FirstWindowLargeOrder witness) :
    PreparedChronologicalReady base capacity scalarWidth empty params within odd nontrivial
      position services input environment Reference state witness := by
  let paid := @paid_single_row_reads base capacity scalarWidth
    (SmallOrder.Preparation.windowBaseCount scalarWidth)
  have supported := @paid empty services witness input environment Reference History historyFinite
    state valid large (@chronologicalSecond scalarWidth position)
    (@chronologicalTableIndex scalarWidth position)
  have readEq := original_division_read_eq_selected_row base capacity scalarWidth empty params
    within odd nontrivial position
  have condition := chronological_division_domain_eq_selected_row capacity scalarWidth position
    witness
  have transferred := read_support_congr readEq.symm condition.symm supported
  exact transferred

private def RetainedChronologicalReady : Prop :=
  ReadSupport (paidRetainedState base capacity scalarWidth empty services input environment
    Reference state)
    (chronologicalDivisionRead base capacity scalarWidth empty params within odd nontrivial
      position) (chronologicalDivisionDomain position witness)

/-- Allocation preserves support of the original paid read at this position. -/
private def AllocatedChronologicalReady : Prop :=
  let prepared := paidPreparedState base capacity scalarWidth empty services input environment
    Reference state
  let read := originalDivisionRead base capacity scalarWidth empty params within odd nontrivial
    position
  let count := Nat.add (Nat.mul 2 (Nat.add scalarWidth 4)) 1
  ReadSupport
    ((MeasurementCells.allocate (model := Call.Control.model services)
      (chronologicalPreparedContext base capacity scalarWidth empty) 2 count).execute
        environment Reference prepared)
    (MeasurementCells.liftInput 2 read count) (chronologicalDivisionDomain position witness)

private lemma allocated_chronological_division_reads
    (valid : PositiveReadDomain state input (Input.valid witness))
    (large : FirstWindowLargeOrder witness) :
    AllocatedChronologicalReady base capacity scalarWidth empty params within odd nontrivial
      position services input environment Reference state witness := by
  delta AllocatedChronologicalReady
  intro prepared read count
  have supported := prepared_chronological_division_reads base capacity scalarWidth empty params
    within odd nontrivial position services input environment Reference state witness valid large
  exact allocate_preserves_read_support services environment count read
    (chronologicalDivisionDomain position witness) prepared supported

private lemma retained_chronological_division_reads
    (valid : PositiveReadDomain state input (Input.valid witness))
    (large : FirstWindowLargeOrder witness) :
    RetainedChronologicalReady base capacity scalarWidth empty params within odd nontrivial
      position services input environment Reference state witness := by
  have allocated := allocated_chronological_division_reads base capacity scalarWidth empty params
    within odd nontrivial position services input environment Reference state witness valid large
  have lifted := chronological_division_read_lifted base capacity scalarWidth empty params within
    odd nontrivial position
  have transferred := read_support_congr lifted rfl allocated
  exact transferred

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
