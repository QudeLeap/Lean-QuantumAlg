/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Built
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Hadamard.Actual
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Hadamard.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Hadamard.Support
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Geometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Entry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Quantum.Support

/-! # The actual selected Seed/H block carries an offset, table and nonzero seed entry -/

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

private abbrev feedbackAllocation :=
  (terminalFeedbackFrame (terminalTableFrame outer capacity high low).1 capacity low).2

private abbrev feedbackOffset :=
  (feedbackAllocation (outer := outer) (capacity := capacity) (high := high)
    (low := low)).transport.liftInput (allocatedOffset (high := high) (low := low) offset)

variable (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State outer Reference (services.HiddenState × History))

private def HasSeedReferenceEntry {ctx : RuntimeCtx .quantum} {R : Register} {H : Type}
    [historyFinite : Fintype H] {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {services : ClassicalOracleModel}
    (seed : SeedHExecutionSource params capacity ctx services R H)
    (initial : Raw capacity) (row : (ctx.register.prod R).Index) : Prop :=
  ∃ reference : R.Index,
    Ne (@SeedHExecutionSource.referenceEntry params capacity ctx services R H historyFinite
      seed initial reference row) (0 : ℂ)

private def seedRecordTableValue {ctx : RuntimeCtx .quantum}
    {capacity scalarWidth length : Nat} (witness : Input.Witness capacity scalarWidth)
    (table : TableFrame ctx capacity length)
    (point : ClassicalAlgorithms.EllipticCurve.Point witness.curve) (record : Store ctx) : Prop :=
  TableFrame.TableValue witness.curve table point record

private def seedRecordReferenceEntry {ctx : RuntimeCtx .quantum} {R : Register} {H : Type}
    [historyFinite : Fintype H] {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {services : ClassicalOracleModel}
    (seed : SeedHExecutionSource params capacity ctx services R H)
    (observed : CInputRef ctx (PointEquality.RawPointShape capacity))
    (store : Store ctx) (row : (ctx.register.prod R).Index) : Prop :=
  @HasSeedReferenceEntry ctx R H historyFinite params capacity services seed
    (originalOffsetBlank (store.read observed)) row

private def SeedRecordDomain {ctx : RuntimeCtx .quantum} {R : Register} {H : Type}
    [historyFinite : Fintype H] {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth length : Nat}
    {services : ClassicalOracleModel}
    (seed : SeedHExecutionSource params capacity ctx services R H)
    (observed : CInputRef ctx (PointEquality.RawPointShape capacity))
    (table : TableFrame ctx capacity length)
    (witness : Input.Witness capacity scalarWidth)
    (point : ClassicalAlgorithms.EllipticCurve.Point witness.curve) : Prop :=
  ∀ (record : Store ctx × (services.HiddenState × (H × (Unit × Unit))))
     (row : (ctx.register.prod R).Index),
    (seed.fullActualBlocks record).matrix row row ≠ 0 →
      rawOffsetDomain witness (record.1.read observed) ∧
        @seedRecordTableValue ctx capacity scalarWidth length witness table point record.1 ∧
        @seedRecordReferenceEntry ctx R H historyFinite params capacity services
          seed observed record.1 row

private def seedPriorRecord {Stored Hidden Earlier : Type}
    (returned : Stored × (Hidden × (Earlier × (Unit × Unit)))) : Stored × (Hidden × Earlier) :=
  (returned.1, (returned.2.1, returned.2.2.1))

private lemma seed_record_domain_from_feedback
    {ctx : RuntimeCtx .quantum} {R : Register} {H : Type} [Fintype H]
    {params : Arithmetic.Sparse.Parameters} {capacity scalarWidth length : Nat}
    {services : ClassicalOracleModel}
    (seed : SeedHExecutionSource params capacity ctx services R H)
    (observed : CInputRef ctx (PointEquality.RawPointShape capacity))
    (table : TableFrame ctx capacity length)
    (witness : Input.Witness capacity scalarWidth)
    (point : ClassicalAlgorithms.EllipticCurve.Point witness.curve)
    (post : ReadSupport seed.state (divisionPostRead table observed)
      (divisionPostDomain witness point))
    (basis : BasisReadSupport seed.state observed (fun value =>
      Query.Sparse.Seed.basis seed.physical (originalOffsetBlank value))) :
    SeedRecordDomain seed observed table witness point := by
  unfold SeedRecordDomain
  intro record row live
  let prior := @seedPriorRecord (Store ctx) services.HiddenState H record
  have native := seed.fullActualBlocks_nonzero record row live
  obtain ⟨reference, mass, entry⟩ := seed.observed_entry_at observed prior (basis prior) row native
  have domains := (divisionPostDomain_read_iff witness point table observed prior.1).mp
    (post prior mass)
  exact ⟨domains.1, domains.2, reference, entry⟩

private abbrev builderFeedbackShapes (width low : Nat) : List CShape :=
  Sampling.Storage.shapes (.shared width) (Nat.pow 2 low)

private def builderFeedbackState {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    {R : Register} {H : Type} [Fintype H] {width window : Nat}
    (runtime : RuntimeBuilderSource services ctx R H width window) (low : Nat) :=
  AllocationSource.terminalStateFrom (Transport.id ctx) rfl R
    (builderFeedbackShapes width low) runtime.result

private def builderFeedbackPostRead {ctx : RuntimeCtx .quantum} {width length : Nat}
    (table : TableFrame ctx width length)
    (observed : CInputRef ctx (PointEquality.RawPointShape width)) (low : Nat) :=
  let frame := (terminalFeedbackFrame ctx width low).2
  divisionPostRead (table.transport frame.transport) (frame.transport.liftInput observed)

private lemma builder_feedback_post
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {R : Register} {H : Type}
    [Fintype H] {width window scalarWidth : Nat}
    (runtime : RuntimeBuilderSource services ctx R H width window) (low : Nat)
    (observed : CInputRef ctx (PointEquality.RawPointShape width))
    (witness : Input.Witness width scalarWidth)
    (point : ClassicalAlgorithms.EllipticCurve.Point witness.curve)
    (post : ReadSupport runtime.result (divisionPostRead runtime.table observed)
      (divisionPostDomain witness point)) :
    ReadSupport (builderFeedbackState runtime low)
      (builderFeedbackPostRead runtime.table observed low) (divisionPostDomain witness point) := by
  have carried := terminal_read_supported R (divisionPostRead runtime.table observed)
    (divisionPostDomain witness point) (builderFeedbackShapes width low) runtime.result post
  unfold builderFeedbackPostRead
  rw [divisionPostRead_liftInput] at carried
  exact carried

private lemma builder_feedback_basis
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {R : Register} {H : Type}
    [Fintype H] {width window : Nat} {shape : CShape} {wires : Nat}
    (runtime : RuntimeBuilderSource services ctx R H width window) (low : Nat)
    (observed : CInputRef ctx shape) (physical : QuantumLayout wires)
    (label : shape.Value → physical.Basis)
    (before : ∀ same : physical.wires = ctx.quantumLayout.wires,
      BasisReadSupport runtime.result observed (fun value =>
        basisOfEqualWires physical ctx.quantumLayout same (label value))) :
    let feedback := terminalFeedbackFrame ctx width low
    ∀ equal : physical.wires = feedback.1.quantumLayout.wires,
      BasisReadSupport (builderFeedbackState runtime low)
        (feedback.2.transport.liftInput observed) (fun value =>
          basisOfEqualWires physical feedback.1.quantumLayout equal (label value)) := by
  exact terminal_basis_supported physical label R runtime.result observed
    (builderFeedbackShapes width low) before

private def ActualSeedPost {scalarWidth : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (point : ClassicalAlgorithms.EllipticCurve.Point witness.curve) : Prop :=
  let column := bankTerminalColumnData bank
  let seed := actualBankSeedHSource bank services environment Reference state
  let observed := feedbackOffset (high := high) (low := low) offset
  ReadSupport seed.state (divisionPostRead column.table observed)
    (divisionPostDomain witness point)

private lemma actual_seed_post {scalarWidth baseCount : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (second : Bool) (index : Fin (baseCount + 1))
    (workFree : BankOffsetWorkFree bank offset)
    (inputs : ReadSupport state (divisionInputs bank.frame offset bank.row)
      (divisionInputDomain witness (signedRowPoint witness second index))) :
    ActualSeedPost bank offset services environment Reference state witness
      (signedRowPoint witness second index) := by
  let runtime := actualBuilderSource bank services environment Reference state
  let read : CInputRef (terminalTableFrame outer capacity high low).1
      (PointEquality.RawPointShape capacity) :=
    allocatedOffset (capacity := capacity) (high := high) (low := low) (outer := outer) offset
  let point := signedRowPoint witness second index
  have result := actual_builder_post bank offset services environment Reference state witness
    large second index workFree inputs
  exact builder_feedback_post runtime low read witness point result

private def ActualSeedBasis : Prop :=
  let seed := actualBankSeedHSource bank services environment Reference state
  let observed := feedbackOffset (high := high) (low := low) offset
  BasisReadSupport seed.state observed (fun value =>
    Query.Sparse.Seed.basis seed.physical (originalOffsetBlank value))

private lemma actual_seed_basis (valid : Store outer → Prop)
    (supported : OffsetSupport bank offset valid state)
    (spec : ClassicalAlgorithms.Modular.ModulusSpec capacity)
    (workFree : BankOffsetWorkFree bank offset) :
    ActualSeedBasis bank offset services environment Reference state := by
  let seed := actualBankSeedHSource bank services environment Reference state
  let runtime := actualBuilderSource bank services environment Reference state
  let read : CInputRef (terminalTableFrame outer capacity high low).1
      (PointEquality.RawPointShape capacity) :=
    allocatedOffset (capacity := capacity) (high := high) (low := low) (outer := outer) offset
  let canonical := QubitLayout.canonical (encoding capacity).width
  let label := fun value => canonical.basisEquiv.symm
    ((encoding capacity).encode (originalOffsetBlank value))
  have result := actual_builder_basis bank offset services environment Reference state
    valid supported spec workFree
  exact builder_feedback_basis runtime low read canonical.toQuantum label result
    seed.physical.sameWires

private lemma actual_seed_observed_domain {scalarWidth baseCount : Nat}
    (witness : Input.Witness capacity scalarWidth)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (second : Bool) (index : Fin (baseCount + 1))
    (workFree : BankOffsetWorkFree bank offset)
    (inputs : ReadSupport state (divisionInputs bank.frame offset bank.row)
      (divisionInputDomain witness (signedRowPoint witness second index)))
    (valid : Store outer → Prop)
    (supported : OffsetSupport bank offset valid state) :
    let column := bankTerminalColumnData bank
    let seed := actualBankSeedHSource bank services environment Reference state
    let observed := feedbackOffset (high := high) (low := low) offset
    SeedRecordDomain seed observed column.table witness (signedRowPoint witness second index) :=
  by
    intro column seed observed
    have post := actual_seed_post bank offset services environment Reference state witness
      large second index workFree inputs
    have basis := actual_seed_basis bank offset services environment Reference state valid
      supported witness.curve.field workFree
    exact seed_record_domain_from_feedback seed observed column.table witness
      (signedRowPoint witness second index) post basis

end

end Query.Sparse.Source.PreparedReset
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
