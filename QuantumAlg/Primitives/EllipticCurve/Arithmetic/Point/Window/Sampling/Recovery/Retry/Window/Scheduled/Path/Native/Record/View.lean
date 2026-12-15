/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Phase.Stores
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Paid.ResultRead
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Paid.Store.Readback
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Raw.Phase
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Record.Agreement
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Paid.Store.Identity
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Raw.OperatorReadback
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Inputs
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Record.Assembly
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.RecordAtNativeInputs

/-! # Keep the exact operators, stores, and their agreement in a typed measured record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Sampling.Recovery Query.Sparse.Sequence ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source QuantumAlg.EllipticCurve.FullRange

noncomputable section

attribute [local irreducible] Circuit.execute Circuit.pathFintype

private structure ScheduledNativeRecordView (ctx : RuntimeCtx .quantum) (R : Register) where
  raw : HilbertOperator R
  native : HilbertOperator R
  scheduledPaid : Store ctx
  nativePaid : Store ctx
  written : Store ctx
  expected : Store ctx
  agrees : ScheduledPathNativeRecordAgreement raw native scheduledPaid nativePaid written expected

private def native_record_view_of_agreement {ctx : RuntimeCtx .quantum} {R : Register}
    {raw native : HilbertOperator R} {scheduledPaid nativePaid written expected : Store ctx}
    (proof : PLift (ScheduledPathNativeRecordAgreement raw native scheduledPaid nativePaid
      written expected)) :
    ScheduledNativeRecordView ctx R :=
  @ScheduledNativeRecordView.mk ctx R raw native scheduledPaid nativePaid written expected
    proof.down

private def raw_fed_record_view_at_native_inputs
    {params : Arithmetic.Sparse.Parameters} {capacity total before later : Nat}
    {outer : RuntimeCtx .quantum} {S : Register}
    (inputs : RetryNativeColumnInputs params capacity total before later outer S)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type}
    [historyFinite : Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (inputs.ports.wires bit) 0 state)
    (code : Circuit (Call.Control.model services) outer outer true)
    (same : (rawFedSourceHead inputs.bank inputs.ports inputs.scratch inputs.coordinates
      services environment Reference).code = code)
    (entry : ScheduledPathPaidReadEntry outer services History)
    (mask : ScheduledPathPaidReadMask inputs.bank services) :
    ScheduledNativeRecordView outer (outer.register.prod (S.prod Reference)) :=
  let proved := @raw_fed_record_at_native_inputs params capacity total before later outer S
    inputs services environment spec Reference History historyFinite state clear code same
    entry mask
  native_record_view_of_agreement proved

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
