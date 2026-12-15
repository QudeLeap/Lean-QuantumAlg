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

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Phase.FromMeasuredLaw
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.RecordAtNativeInputs

/-! # The cast-free phase assembly at one exact selected native input -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Sampling.Recovery Query.Sparse.Sequence ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source QuantumAlg.EllipticCurve.FullRange

noncomputable section

attribute [local irreducible] Circuit.execute Circuit.pathFintype


variable
    {params : Arithmetic.Sparse.Parameters} {capacity total before later : Nat}
    {outer : RuntimeCtx .quantum} {S : Register}
    (inputs : RetryNativeColumnInputs params capacity total before later outer S)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type}
    [historyFinite : Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (inputs.ports.wires bit) 0 state)
    (code : Circuit (Call.Control.model services) outer outer true)
    (codeSame : (rawFedSourceHead inputs.bank inputs.ports inputs.scratch inputs.coordinates
      services environment Reference).code = code)

private def input_operators :=
  @raw_fed_path_operator_transport params capacity inputs.rows inputs.high
    inputs.low total before later outer inputs.bank inputs.ports inputs.scratch S
    inputs.coordinates services environment spec Reference History historyFinite state clear
    code codeSame

private def input_paid_stores :=
  @raw_fed_path_paid_store_readback params capacity inputs.rows inputs.high
    inputs.low total before later outer inputs.bank inputs.ports inputs.scratch S
    inputs.coordinates services environment spec Reference History historyFinite state clear
    code codeSame

-- The measured phase combines operator transport and paid readback at the same native inputs.
private def raw_fed_phase_from_measured_law_at_inputs
    (position : Fin (completedWindowCount total))
    (cuts : ScheduledPhasePorts capacity position inputs.ports)
    (entry : ScheduledPathPaidReadEntry outer services History)
    (mask : ScheduledPathPaidReadMask inputs.bank services)
    (geometry : AffinePhaseGeometry inputs.ports (S.prod Reference)) :=
  let reference := S.prod Reference
  let operators := @input_operators params capacity total before later outer S inputs
    services environment spec Reference History historyFinite state clear code codeSame
  let stores := @input_paid_stores params capacity total before later outer S inputs
    services environment spec Reference History historyFinite state clear code codeSame
  let agreement := @raw_fed_record_at_native_inputs params capacity total before later outer S
    inputs services environment spec Reference History historyFinite state clear code codeSame
    entry mask
  @scheduled_path_phase_from_measured_law outer total (seedActiveWidth inputs.high inputs.low)
    _ _ inputs.ports capacity position cuts reference _ _ operators stores entry mask
    entry.1 _ _ agreement.down geometry

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
