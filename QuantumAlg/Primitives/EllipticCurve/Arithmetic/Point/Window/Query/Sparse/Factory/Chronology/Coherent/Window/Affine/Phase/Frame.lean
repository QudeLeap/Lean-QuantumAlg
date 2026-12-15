/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Measurement.Application
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Measured.Certificate
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.MeasuredColumnNormal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Native.Measured
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.RawNative
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Seed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase.Geometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Retained.Writes
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule

/-! # A symbolic retained bank fixes both measured-column providers -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] QuantumLayout.register

private abbrev retained_affine_phase_register (frame : RuntimeCtx .quantum)
    (source reference : Register) : Register :=
  let paired := Register.prod source reference
  Register.prod frame.register paired

private def retained_affine_phase_domain {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low total start before later scalarWidth : Nat}
    {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low ctx)
    (fit : Nat.le (Nat.add start (seedActiveWidth high low)) total) {S : Register}
    (coordinates : S.Index ≃
      (Qubits (Nat.add before (Nat.add (seedActiveWidth high low) later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (state : State (RetainedReadoutCtx ctx total) (S.prod Reference)
      (services.HiddenState × History))
    (clear : RetainedReadoutClear bank fit state)
    (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (reference : (S.prod Reference).Index) :
    AffinePointNativeRecord (outer := RetainedReadoutCtx ctx total) services History → Prop :=
  let outer := RetainedReadoutCtx ctx total
  let retained := retainWindowBankData bank total
  let ports := retainedWindowPorts bank total start fit
  let scratch := retained_readout_scratch ctx total
  let specialize := @native_measure_affine_domain params capacity rows high low total before
    later scalarWidth
  let measure := @specialize outer retained ports scratch S
  @measure coordinates services environment Reference History historyFinite state clear data
    reference

private def retained_affine_phase_paid_certificate {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low total start before later scalarWidth : Nat}
    {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low ctx)
    (fit : Nat.le (Nat.add start (seedActiveWidth high low)) total) {S : Register}
    (coordinates : S.Index ≃
      (Qubits (Nat.add before (Nat.add (seedActiveWidth high low) later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (state : State (RetainedReadoutCtx ctx total) (S.prod Reference)
      (services.HiddenState × History))
    (clear : RetainedReadoutClear bank fit state)
    (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (geometry : AffinePhaseGeometry (retainedWindowPorts bank total start fit)
      (S.prod Reference)) :=
  let specification := @original_field_specification params capacity scalarWidth data
  let specialize := @paid_window_phase_certificate params capacity rows high low total start
    before later
  let certify := @specialize ctx bank fit S
  @certify coordinates services environment specification Reference History historyFinite state
    clear geometry

private def retained_affine_phase_native_columns {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low total start before later scalarWidth : Nat}
    {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low ctx)
    (fit : Nat.le (Nat.add start (seedActiveWidth high low)) total) {S : Register}
    (coordinates : S.Index ≃
      (Qubits (Nat.add before (Nat.add (seedActiveWidth high low) later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (state : State (RetainedReadoutCtx ctx total) (S.prod Reference)
      (services.HiddenState × History))
    (clear : RetainedReadoutClear bank fit state)
    (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (reference : (S.prod Reference).Index) :=
  let outer := RetainedReadoutCtx ctx total
  let retained := retainWindowBankData bank total
  let ports := retainedWindowPorts bank total start fit
  let scratch := retained_readout_scratch ctx total
  let specialize := @verified_affine_native_columns params capacity rows high low total before
    later scalarWidth
  let measure := @specialize outer retained ports scratch S
  @measure coordinates services environment Reference History historyFinite state clear data
    reference

private abbrev assemble_retained_affine_phase_frame {Entry Mask Digit : Type} {R : Register}
    (admission : Entry → Prop)
    (certificate : Entry → Mask × Digit → MeasuredAffineCertificate R)
    (native : ∀ entry (_ : Mask) (_ : Digit), admission entry → MeasuredActionProof R) :
    MeasuredPhaseFrame Entry (Mask × Digit) R :=
  @measured_phase_frame_from_pair Entry Mask Digit R certificate
    (fun entry _ _ => admission entry) native

private def retained_affine_phase_frame {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low total start before later scalarWidth : Nat}
    {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low ctx)
    (fit : Nat.le (Nat.add start (seedActiveWidth high low)) total) {S : Register}
    (coordinates : S.Index ≃
      (Qubits (Nat.add before (Nat.add (seedActiveWidth high low) later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (state : State (RetainedReadoutCtx ctx total) (S.prod Reference)
      (services.HiddenState × History))
    (clear : RetainedReadoutClear bank fit state)
    (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (reference : (S.prod Reference).Index)
    (geometry : AffinePhaseGeometry (retainedWindowPorts bank total start fit)
      (S.prod Reference)) :=
  let outer := RetainedReadoutCtx ctx total
  let retained := retainWindowBankData bank total
  let Entry := AffinePointNativeRecord (outer := outer) services History
  let Mask := AffinePointNativeOutcome retained services
  let Digit := Bits (seedActiveWidth high low)
  let register := retained_affine_phase_register outer S Reference
  let valid : Entry → Prop :=
    @retained_affine_phase_domain params capacity rows high low total start before later
      scalarWidth ctx bank fit S coordinates services environment Reference History
      historyFinite state clear data reference
  let certificate : Entry → Mask × Digit → MeasuredAffineCertificate register :=
    @retained_affine_phase_paid_certificate params capacity rows high low
    total start before later scalarWidth ctx bank fit S coordinates services environment Reference
    History historyFinite state clear data geometry
  let checked : ∀ entry (_ : Mask) (_ : Digit), valid entry → MeasuredActionProof register :=
    @retained_affine_phase_native_columns params capacity rows high low total start
    before later scalarWidth ctx bank fit S coordinates services environment Reference History
    historyFinite state clear data reference
  let assemble := @assemble_retained_affine_phase_frame Entry Mask Digit register valid
  assemble certificate checked

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
