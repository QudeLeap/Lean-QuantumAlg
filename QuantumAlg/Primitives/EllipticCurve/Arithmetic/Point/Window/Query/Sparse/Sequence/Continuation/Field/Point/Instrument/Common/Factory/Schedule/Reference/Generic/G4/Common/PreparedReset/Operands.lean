/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.First
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Entry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Prepared
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Support
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Geometry
import all QuantumAlg.Core.Algorithm.ClassicalOp.Input.Map
import all QuantumAlg.Components.Classical.EllipticCurve.Input.Validity
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Cutoff
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Operands
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.First.Reset

/-! # Actual signed-row inputs survive the real first reset -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.PreparedReset

open Execution ClassicalWorkspace ClassicalRoutines.EllipticCurve
open ClassicalRoutines.EllipticCurve.WindowTables Window.Source

noncomputable section

private lemma mapStorage_retained {ctx : RuntimeCtx .quantum} {shape : CShape}
    (input : CInputRef ctx shape) (key : StorageKey) (stored : CShape) (fresh : key ∉ ctx.keys) :
    input.mapStorage (fun cell => cell.underRetained key stored fresh) =
      input.underRetained key stored fresh := by
  induction input with
  | storage cell => rfl
  | product left right leftIH rightIH => exact congrArg₂ CInputRef.product leftIH rightIH
  | fixedVector entries ih => exact congrArg CInputRef.fixedVector (funext ih)
  | first entry ih => exact congrArg CInputRef.first ih
  | second entry ih => exact congrArg CInputRef.second ih
  | vectorGet entry index ih => exact congrArg (fun value => value.vectorGet index) ih
  | bitsGet entry index ih => exact congrArg (fun value => value.bitsGet index) ih
  | wordBitGet entry index ih => exact congrArg (fun value => value.wordBitGet index) ih

private lemma retained_transport_lifts {ctx : RuntimeCtx .quantum} {shape : CShape}
    (input : CInputRef ctx shape) (count : Nat) :
    (windowResultTransport ctx count).liftInput input = MeasurementCells.liftInput 2 input count :=
  by
    induction count with
    | zero => exact Transport.liftInput_id input
    | succ count ih =>
      let mid := MeasurementCells.context ctx 2 count
      let source := windowResultTransport ctx count
      let key := mid.canonicalFreshKey
      let fresh := mid.canonicalFreshKey_fresh
      change input.mapStorage (fun cell => (source.liftStorage cell).underRetained key
        (.finite 2) fresh) = (MeasurementCells.liftInput 2 input count).underRetained key
          (.finite 2) fresh
      have compose := CInputRef.input_mapStorage_compose
        (fun {_} cell => source.liftStorage cell)
        (fun {_} cell => cell.underRetained key (.finite 2) fresh) input
      have retained := mapStorage_retained (source.liftInput input) key (.finite 2) fresh
      exact compose.trans (retained.trans
        (congrArg (fun lifted => lifted.underRetained key (.finite 2) fresh) ih))

private lemma density_has_live_diagonal {R : Register} (density : DensityOperator R)
    (positive : 0 < density.mass) : ∃ row, density.matrix row row ≠ 0 := by
  classical
  by_contra none
  have zero (row : R.Index) : density.matrix row row = 0 := by
    by_contra live
    exact none ⟨row, live⟩
  have traceZero : Matrix.trace density.matrix = 0 := by
    unfold Matrix.trace
    apply Finset.sum_eq_zero
    intro row _
    exact zero row
  have massZero : density.mass = 0 := by
    simp [DensityOperator.mass, traceZero]
  exact (not_lt_of_ge massZero.le) positive

private def FirstWindowLargeOrder {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth) : Prop :=
  ¬ Nat.le witness.instanceData.subgroupOrder (SmallOrder.cutoff scalarWidth)

private def firstWindowPoint {capacity scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth) :
    ClassicalAlgorithms.EllipticCurve.Point witness.curve :=
  let index := originalFirstIndex scalarWidth
  signedRowPoint witness (Bool.not (Nat.beq index.stream.val 0)) (originalWindowTableIndex index)

private def PositiveReadDomain {ctx : RuntimeCtx .quantum} {Reference : Register}
    {History : Type} [Fintype History] {shape : CShape} (state : State ctx Reference History)
    (input : CInputRef ctx shape) (property : shape.Value → Prop) : Prop :=
  ∀ returned, 0 < (state.block returned).mass → property (returned.1.read input)

private lemma positive_read_domain_input_eq
    {ctx : RuntimeCtx .quantum} {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference History) {shape : CShape}
    {old actual : CInputRef ctx shape} (property : shape.Value → Prop)
    (placed : old = actual) (supported : PositiveReadDomain state old property) :
    PositiveReadDomain state actual property :=
  placed ▸ supported

private lemma positive_read_lift_of_supported_store
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    {Reference : Register} {Earlier Current : Type} [Fintype Earlier] [Fintype Current]
    (original : State ctx Reference (services.HiddenState × Earlier)) (count : Nat)
    (state : State (MeasurementCells.context ctx 2 count) Reference
      (services.HiddenState × Current))
    {shape : CShape} (input : CInputRef ctx shape) (property : shape.Value → Prop)
    (originalDomain : PositiveReadDomain original input property)
    (label : Store (MeasurementCells.context ctx 2 count) →
      (MeasurementCells.context ctx 2 count).register.Index)
    (supported : Supported (OriginalStoreReads (model := Call.Control.model services) original
      count) label state) :
    PositiveReadDomain state (MeasurementCells.liftInput 2 input count) property := by
  intro returned mass
  obtain ⟨row, live⟩ := density_has_live_diagonal _ mass
  obtain ⟨⟨entry, positive, agrees⟩, _⟩ := supported returned row.1 row.2 live
  rw [agrees input]
  exact originalDomain entry positive

private lemma division_inputs_lift_with_offset {kind : ProblemKind}
    {outer inner : RuntimeCtx kind} {width rowCount : Nat}
    (frame : Outer.Frame outer width rowCount) (lift : Transport outer inner)
    (offset : CInputRef outer (PointEquality.RawPointShape width)) (row : Fin rowCount)
    {actual : CInputRef inner (PointEquality.RawPointShape width)}
    (same : @Eq (CInputRef inner (PointEquality.RawPointShape width))
      (@Transport.liftInput kind outer inner lift (PointEquality.RawPointShape width) offset)
      actual) :
    @Eq (CInputRef inner (divisionInputShape width))
      (@Transport.liftInput kind outer inner lift (divisionInputShape width)
        (@divisionInputs kind outer width rowCount frame offset row))
      (@divisionInputs kind inner width rowCount (frame.transport lift) actual row) := by
  cases same
  exact @divisionInputs_liftInput kind outer inner width rowCount frame lift offset row

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
    (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (odd : Arithmetic.Sparse.modulus params % 2 = 1)
    (nontrivial : 1 < Arithmetic.Sparse.modulus params)
    (services : ClassicalOracleModel) (input : CInputRef base (Input.shape capacity scalarWidth))
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [historyFinite : Fintype History]
    (state : State base Reference (services.HiddenState × History))

private def paidFirstResetState :=
  let index := originalFirstIndex scalarWidth
  let bank := firstBank base capacity scalarWidth empty params within odd nontrivial
  let current := paidRetainedState base capacity scalarWidth empty services input environment
    Reference state
  let reset := retainedWindowReset bank (Nat.add scalarWidth 4) index.start
    (first_window_within capacity scalarWidth) services
  reset.execute environment Reference current

private def firstDivisionRead :=
  let bank := firstBank base capacity scalarWidth empty params within odd nontrivial
  divisionInputs bank.frame (firstOffset base capacity scalarWidth empty) bank.row

private def firstRetainedDivisionRead :=
  let kept := firstRetainedBank base capacity scalarWidth empty params within odd nontrivial
  divisionInputs kept.frame (firstRetainedOffset base capacity scalarWidth empty) kept.row

private lemma first_division_read_lifted :
    MeasurementCells.liftInput 2
      (firstDivisionRead base capacity scalarWidth empty params within odd nontrivial)
      (cells scalarWidth) =
    firstRetainedDivisionRead base capacity scalarWidth empty params within odd nontrivial := by
  let bank := firstBank base capacity scalarWidth empty params within odd nontrivial
  let ctx := preparedCtx base capacity scalarWidth empty
  let before := firstOffset base capacity scalarWidth empty
  let after := firstRetainedOffset base capacity scalarWidth empty
  let count := cells scalarWidth
  let lifted := windowResultTransport ctx count
  let read := firstDivisionRead base capacity scalarWidth empty params within odd nontrivial
  have contextOffset : lifted.liftInput before = after := retained_transport_lifts before count
  have placedRead :=
    division_inputs_lift_with_offset bank.frame lifted before bank.row contextOffset
  have retainedRead := (retained_transport_lifts read count).symm
  exact retainedRead.trans placedRead


private lemma paid_initial_division_inputs (witness : Input.Witness capacity scalarWidth)
    (validInput : PositiveReadDomain state input (Input.valid witness))
    (large : FirstWindowLargeOrder witness) :
    PositiveReadDomain
      (paidPreparedState base capacity scalarWidth empty services input environment Reference state)
      (firstDivisionRead base capacity scalarWidth empty params within odd nontrivial)
      (divisionInputDomain witness (firstWindowPoint witness)) := by
  let index := originalFirstIndex scalarWidth
  exact @factory_division_input_domain base capacity scalarWidth
    (baseCount scalarWidth) empty services witness input environment Reference History historyFinite
    state validInput large (Bool.not (Nat.beq index.stream.val 0)) (originalWindowTableIndex index)

private lemma paid_first_reset_support :
    OffsetSupport (firstRetainedBank base capacity scalarWidth empty params within odd nontrivial)
      (firstRetainedOffset base capacity scalarWidth empty)
      (MatchesPaidStore base capacity scalarWidth empty services input environment Reference state)
      (paidFirstResetState base capacity scalarWidth empty params within odd nontrivial
        services input environment Reference state) :=
  @paid_first_reset_offset_support base capacity scalarWidth empty params within odd
    nontrivial services input environment Reference History historyFinite state

private lemma first_reset_division_inputs (witness : Input.Witness capacity scalarWidth)
    (validInput : PositiveReadDomain state input (Input.valid witness))
    (large : FirstWindowLargeOrder witness) :
    PositiveReadDomain
      (paidFirstResetState base capacity scalarWidth empty params within odd nontrivial
        services input environment Reference state)
      (firstRetainedDivisionRead base capacity scalarWidth empty params within odd nontrivial)
      (divisionInputDomain witness (firstWindowPoint witness)) := by
  let read := firstDivisionRead base capacity scalarWidth empty params within odd nontrivial
  let original := paidPreparedState base capacity scalarWidth empty services input environment
    Reference state
  let current := paidFirstResetState base capacity scalarWidth empty params within odd nontrivial
    services input environment Reference state
  have initial := paid_initial_division_inputs base capacity scalarWidth empty params within
    odd nontrivial services input environment Reference state witness validInput large
  have supported := paid_first_reset_support base capacity scalarWidth empty params within odd
    nontrivial services input environment Reference state
  let placed := firstRetainedBank base capacity scalarWidth empty params within odd nontrivial
  let offset := firstRetainedOffset base capacity scalarWidth empty
  let property := divisionInputDomain witness (firstWindowPoint witness)
  have actual := positive_read_lift_of_supported_store (services := services) original
    (cells scalarWidth) current read property initial (offsetBasis placed offset) supported
  exact positive_read_domain_input_eq current property
    (first_division_read_lifted base capacity scalarWidth empty params within odd nontrivial)
    actual

end

end Query.Sparse.Source.PreparedReset
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
