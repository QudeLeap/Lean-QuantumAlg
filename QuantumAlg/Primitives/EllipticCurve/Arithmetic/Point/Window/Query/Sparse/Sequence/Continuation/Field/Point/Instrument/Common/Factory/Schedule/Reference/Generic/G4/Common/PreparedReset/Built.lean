/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Builder.Source.Data
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Quantum.Result
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Geometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Support
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Entry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Builder.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Quantum.Support
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Protection

/-! # The real table allocation and row builder preserve first-window support -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.PreparedReset

open Execution EncodedBit ClassicalWorkspace
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open Window.Source Query.Sparse.Sequence

noncomputable section

variable {params : Arithmetic.Sparse.Parameters} {capacity rowCount high low : Nat}
    {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (offset : CInputRef outer (PointEquality.RawPointShape capacity))

private abbrev tableAllocation :=
  (terminalTableFrame outer capacity high low).2

private abbrev allocatedOffset :=
  (tableAllocation (outer := outer) (capacity := capacity) (high := high)
    (low := low)).transport.liftInput offset

private abbrev paidTableData :=
  bankTableData (highRemaining := high) (lowWidth := low) bank.frame bank.row
    (tableAllocation (outer := outer) (capacity := capacity) (high := high) (low := low))

private def BankOffsetWorkFree : Prop :=
  ∀ key : StorageKey, key ∈ Outer.Frame.workKeys bank.frame → key ∉ offset.storageKeys

private def ReadSupport {ctx : RuntimeCtx .quantum} {Reference : Register}
    {History : Type} [Fintype History] {shape : CShape} (current : State ctx Reference History)
    (input : CInputRef ctx shape) (property : shape.Value → Prop) : Prop :=
  ∀ returned, 0 < (current.block returned).mass → property (returned.1.read input)

private def BasisReadSupport {ctx : RuntimeCtx .quantum} {Reference : Register}
    {History : Type} [Fintype History] {shape : CShape}
    (current : State ctx Reference History) (input : CInputRef ctx shape)
    (label : shape.Value → ctx.register.Index) : Prop :=
  ∀ (returned : Store ctx × History) (basis : ctx.register.Index) (reference : Reference.Index),
    basis ≠ label (returned.1.read input) →
    (current.block returned).matrix (basis, reference) (basis, reference) = 0

variable (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State outer Reference (services.HiddenState × History))

private abbrev bankTableShapes (capacity high low : Nat) : List CShape :=
  Outer.tableShapes capacity (Nat.pow 2 (Nat.add (Nat.add high low) 1))

private def actualBuilderInputState :=
  AllocationSource.terminalStateFrom (Transport.id outer) rfl Reference
    (bankTableShapes capacity high low) state

private def actualBuilderSource :=
  RuntimeBuilderSource.ofData (services := services) (paidTableData bank) environment
    (actualBuilderInputState (high := high) (low := low) (capacity := capacity)
      services Reference state)

private def AllocatedBuilderInputs {scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (point : ClassicalAlgorithms.EllipticCurve.Point witness.curve) : Prop :=
  let observed := allocatedOffset (high := high) (low := low) offset
  let current :=
    actualBuilderInputState (high := high) (low := low) (capacity := capacity)
      services Reference state
  let table := paidTableData bank
  ∀ returned, 0 < (current.block returned).mass →
    rawOffsetDomain witness (returned.1.read observed) ∧
      divisionOperandDomain witness.curve point
        (returned.1.read (divisionBuilderOperands table))

private lemma actual_builder_allocated_inputs {scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (point : ClassicalAlgorithms.EllipticCurve.Point witness.curve)
    (supported : ReadSupport state (divisionInputs bank.frame offset bank.row)
      (divisionInputDomain witness point)) :
    AllocatedBuilderInputs bank offset services Reference state witness point := by
  let allocation := tableAllocation (outer := outer) (capacity := capacity) (high := high)
    (low := low)
  let current :=
    actualBuilderInputState (high := high) (low := low) (capacity := capacity)
      services Reference state
  have liveInputs := terminal_read_supported Reference (divisionInputs bank.frame offset bank.row)
    (divisionInputDomain witness point) (bankTableShapes capacity high low) state supported
  exact allocated_builder_supported_domain witness point bank.frame allocation.transport
    allocation.cells allocation.distinct allocation.separated bank.row offset Reference current
    liveInputs

private lemma paid_table_offset_free (workFree : BankOffsetWorkFree bank offset) :
    let table := paidTableData bank
    let observed := allocatedOffset (high := high) (low := low) offset
    ∀ key ∈ table.outputKeys, key ∉ observed.storageKeys := by
  let allocation := tableAllocation (outer := outer) (capacity := capacity) (high := high)
    (low := low)
  exact Outer.Frame.tableFrame_outputKeys_avoids_original bank.frame allocation.transport
    allocation.cells allocation.distinct allocation.separated bank.row offset workFree

private lemma builder_post_on_actual_result {service : ClassicalOracleModel}
    {ctx : RuntimeCtx .quantum} {R : Register} {H : Type} [Fintype H] {width window : Nat}
    (source : RuntimeBuilderSource service ctx R H width window)
    {shape : CShape} (input : CInputRef ctx shape) (property : shape.Value → Prop)
    (post : ∀ returned, 0 < (source.blocks returned).mass → property (returned.1.read input)) :
    ReadSupport source.result input property := by
  intro returned positive
  rw [RuntimeBuilderSource.result_blocks] at positive
  exact post returned positive

private lemma supported_zero_off_label {ctx : RuntimeCtx .quantum} {R : Register}
    {H : Type} [Fintype H] (state : State ctx R H)
    (valid : Store ctx → Prop) (label : Store ctx → ctx.register.Index)
    (supported : Supported valid label state) :
    ∀ entry basis reference, basis ≠ label entry.1 →
      (state.block entry).matrix (basis, reference) (basis, reference) = 0 := by
  intro entry basis reference outside
  by_contra live
  exact outside (supported entry basis reference live).2

private lemma actual_builder_post {scalarWidth baseCount : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (second : Bool) (index : Fin (baseCount + 1))
    (workFree : BankOffsetWorkFree bank offset)
    (supported : ReadSupport state (divisionInputs bank.frame offset bank.row)
      (divisionInputDomain witness (signedRowPoint witness second index))) :
    let source := actualBuilderSource bank services environment Reference state
    let observed := allocatedOffset (high := high) (low := low) offset
    ReadSupport source.result (divisionPostRead source.table observed)
      (divisionPostDomain witness (signedRowPoint witness second index)) := by
  let source := actualBuilderSource bank services environment Reference state
  let observed := allocatedOffset (high := high) (low := low) offset
  let point := signedRowPoint witness second index
  have domains := actual_builder_allocated_inputs bank offset services Reference state witness point
    supported
  have result := RuntimeBuilderSource.supported_post_domain source witness large
    (Nat.succ_le_succ bank.bounded) observed second index
      (paid_table_offset_free bank offset workFree) domains
  exact builder_post_on_actual_result source (divisionPostRead source.table observed)
    (divisionPostDomain witness point) result

private lemma actual_builder_basis (valid : Store outer → Prop)
    (supported : OffsetSupport bank offset valid state)
    (spec : ClassicalAlgorithms.Modular.ModulusSpec capacity)
    (workFree : BankOffsetWorkFree bank offset) :
    let source := actualBuilderSource bank services environment Reference state
    let observed := allocatedOffset (capacity := capacity) (high := high) (low := low) offset
    let physical := (QubitLayout.canonical (encoding capacity).width).toQuantum
    let label := fun value => (QubitLayout.canonical (encoding capacity).width).basisEquiv.symm
      ((encoding capacity).encode (originalOffsetBlank value))
    ∀ same : physical.wires = (terminalTableFrame outer capacity high low).1.quantumLayout.wires,
    BasisReadSupport source.result observed (fun value =>
      basisOfEqualWires physical _ same (label value)) := by
  intro source observed physical label same
  have outerSupport := supported_zero_off_label state valid (offsetBasis bank offset) supported
  have current := terminal_basis_supported (outer := outer)
    (shape := PointEquality.RawPointShape capacity) physical label Reference state offset
      (bankTableShapes capacity high low) (fun _ => outerSupport)
  exact source.result_observed_support spec observed (paid_table_offset_free bank offset workFree)
    (fun value basis => basis = basisOfEqualWires physical _ same (label value)) (current same)

end

end Query.Sparse.Source.PreparedReset
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
