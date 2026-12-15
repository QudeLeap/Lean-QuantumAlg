/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Initial
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Protection
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Sequence
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.BorrowedInput.Prepared

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Sequence.Read

/-! # The verifier reads the original borrowed input after the actual sparse windows -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

namespace Query.Sparse.Source

noncomputable section

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular ClassicalRoutines.EllipticCurve
open Query.Sparse.Source.PreparedReset

private lemma original_factory_work_avoids_borrowed (base : RuntimeCtx .quantum)
    (width scalarWidth baseCount : Nat) (empty : base.quantumWires = [])
    {shape : CShape} (input : CInputRef base shape) :
    ∀ key ∈ (Factory.Prepared.tableFrame base width scalarWidth baseCount empty).workKeys,
      key ∉ (Factory.Prepared.originalInput base width scalarWidth baseCount empty
        input).storageKeys := by
  unfold Factory.Prepared.tableFrame Factory.Prepared.originalInput
  rw [WindowTables.Outer.Frame.workKeys_transport, Transport.liftInput_storageKeys]
  unfold SmallOrder.Preparation.tableFrame SmallOrder.Preparation.originalInput
    OffsetPoint.Runtime.Preparation.tableFrame OffsetPoint.Runtime.Preparation.originalInput
    WindowTables.Outer.Preparation.Signed.retainedFrame
  exact WindowTables.Outer.Frame.retained_workKeys_avoid_original
    (OffsetPoint.Runtime.resultCtx (SmallOrder.Prefix.post base scalarWidth) width) width
    (2 * (baseCount + 1))
    (OffsetPoint.Runtime.Preparation.afterOffset (SmallOrder.Prefix.liftInput scalarWidth input))

private lemma sequence_keeps_borrowed_reads
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {width : Nat}
    (environment : (Call.Control.model services).Environment)
    {shape : CShape} (read : CInputRef ctx shape) (valid : shape.Value → Prop)
    (window : Sampling.WindowIndex width → Circuit (Call.Control.model services) ctx ctx)
    (kept : ∀ index, CircuitReadSupport environment read valid (window index))
    (indices : List (Sampling.WindowIndex width)) :
    CircuitReadSupport environment read valid (Sampling.sequenceCode window indices) :=
  Sampling.sequenceCode_keeps_property environment window
    (fun store => valid (store.read read)) kept indices

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  {services : ClassicalOracleModel}
  (environment : (Call.Control.model services).Environment)

private lemma scheduled_window_preserves_borrowed_read
    (modulus : ModulusSpec capacity) {shape : CShape}
    (input : CInputRef base shape) (valid : shape.Value → Prop)
    (index : Sampling.WindowIndex (scalarWidth + 4)) :
    CircuitReadSupport environment (originalRetainedRead base capacity scalarWidth empty input)
      valid (chronologicalWindowCode base capacity scalarWidth empty params within odd nontrivial
        services index) := by
  let count := SmallOrder.Preparation.windowBaseCount scalarWidth
  let bank := chronologicalBankProgramData base capacity scalarWidth empty params within odd
    nontrivial index
  have free := original_factory_work_avoids_borrowed base capacity scalarWidth count empty input
  exact retained_window_reads bank (scalarWidth + 4)
    (originalPreparedRead base capacity scalarWidth empty input) index.start
    (chronological_window_within index capacity) environment valid modulus free

/-- The whole actual chronology preserves the original input read used by the paid verifier. -/
private lemma scheduled_borrowed_input_support
    (modulus : ModulusSpec capacity) {shape : CShape}
    (input : CInputRef base shape) (valid : shape.Value → Prop) :
    let window := chronologicalWindowCode base capacity scalarWidth empty params within odd
      nontrivial services
    CircuitReadSupport environment (originalRetainedRead base capacity scalarWidth empty input)
      valid (Sampling.sequenceCode window (Sampling.schedule (scalarWidth + 4))) :=
  sequence_keeps_borrowed_reads environment _ valid _
    (scheduled_window_preserves_borrowed_read base capacity scalarWidth empty params within odd
      nontrivial environment modulus input valid) (Sampling.schedule (scalarWidth + 4))

private abbrev ScheduledBorrowedReadAfter
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {shape : CShape}
    (environment : (Call.Control.model services).Environment) (reference : Register)
    {History : Type} [Fintype History]
    (code : Circuit (Call.Control.model services) ctx ctx true)
    (state : State ctx reference (services.HiddenState × History))
    (observed : CInputRef ctx shape) (valid : shape.Value → Prop) : Prop :=
  ReadSupport (code.execute environment reference state) observed valid

/-- The exact paid sampler and all actual windows retain the original complete certified input. -/
private lemma paid_scheduled_borrowed_input_support
    (modulus : ModulusSpec capacity)
    (witness : Input.Witness capacity scalarWidth)
    (input : CInputRef base (Input.shape capacity scalarWidth))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (legal : PositiveReadDomain state input (Input.valid witness))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth) :
    let source := paidRetainedState base capacity scalarWidth empty services input environment
      Reference state
    let window := chronologicalWindowCode base capacity scalarWidth empty params within odd
      nontrivial services
    let code := Sampling.sequenceCode window (Sampling.schedule (scalarWidth + 4))
    let observed := originalRetainedRead base capacity scalarWidth empty input
    let valid := @Input.valid capacity scalarWidth witness
    ScheduledBorrowedReadAfter environment Reference code source observed valid := by
  intro source window code observed valid
  unfold ScheduledBorrowedReadAfter
  have original := paid_retained_original_input_support base capacity scalarWidth empty
    services witness input environment Reference state legal large
  have preserved := scheduled_borrowed_input_support base capacity scalarWidth empty params
    within odd nontrivial environment modulus input (Input.valid witness)
  exact preserved Reference _ source original

end

end Query.Sparse.Source

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
