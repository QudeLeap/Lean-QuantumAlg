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

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Measured.PhaseAtInputs
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Measured.Action.Raw.Fields
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Geometry.Bases
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.GeometryAt
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.AffineGeometry

/-! # Assemble the exact paid phase at the original arithmetic amplitude -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Sampling.Recovery Query.Sparse.Sequence ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source QuantumAlg.EllipticCurve.FullRange

noncomputable section

attribute [local irreducible] Circuit.execute Circuit.pathFintype



private lemma actual_retry_phase_geometry_amplitude
    (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
    (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
    (within : Nat.le (Arithmetic.Sparse.width params) capacity)
    (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
    (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
    (services : ClassicalOracleModel) (Reference : Register)
    (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (external : Reference.Index) :
    let geometry := @retry_native_field_geometry_at_cut base capacity scalarWidth empty params
      within odd nontrivial services Reference data external
    geometry.amplitude = Inputs.originalPointWordAmplitude capacity := by
  dsimp only [retry_native_field_geometry_at_cut, actual_retry_affine_geometry,
    affine_geometry_for_window_ports]

private def use_original_amplitude {ctx : RuntimeCtx .quantum} {total active : Nat}
    {ports : Ports ctx total active} {R : Register} {kept : Prop} {result : Sort _}
    {paid : Store ctx} {bits : Bits active} {op : HilbertOperator (ctx.register.prod R)}
    (geometry : AffinePhaseGeometry ports R) {amplitude : ℂ} (same : geometry.amplitude = amplitude)
    (combine : kept → AffineNativeActionLaw geometry paid bits op → result) :=
  let weight := fun value : ℂ =>
    @paid_weight_at_native_basis ctx total active R ports paid bits value geometry.released.native
  let cleared := clearMeasuredDigit ports R geometry.released.native
  fun (retained : kept) (law : PointColumnAction op geometry.initial cleared (weight amplitude)) =>
    let agree := congrArg (PointColumnAction op geometry.initial cleared) (congrArg weight same)
    combine retained (agree.mpr law)

-- The phase construction aligns the paid readback with the original amplitude at this mask.
private def raw_fed_phase_with_original_amplitude_at_inputs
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
    (position : Fin (completedWindowCount total))
    (cuts : ScheduledPhasePorts capacity position inputs.ports)
    (entry : ScheduledPathPaidReadEntry outer services History)
    (mask : ScheduledPathPaidReadMask inputs.bank services)
    (geometry : AffinePhaseGeometry inputs.ports (S.prod Reference))
    (sameAmplitude : geometry.amplitude = Inputs.originalPointWordAmplitude capacity) :=
  use_original_amplitude geometry sameAmplitude
    (@raw_fed_phase_from_measured_law_at_inputs params capacity total before later outer S
      inputs services environment spec Reference History historyFinite state clear code codeSame
      position cuts entry mask geometry)

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
