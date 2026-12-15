/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.RecordedPhaseJoin

/-! # Certify the actual paid phase from one already oriented measured action law -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source
open QuantumAlg.EllipticCurve.FullRange

noncomputable section

private lemma measured_action_law_at_named_fields {R : Register}
    (action : MeasuredActionProof R) {operator : HilbertOperator R}
    {source finish : R.Index} {coefficient : ℂ}
    (sameOperator : action.operator = operator) (sameSource : action.start = source)
    (sameFinish : action.stop = finish) (sameCoefficient : action.coefficient = coefficient) :
    PointColumnAction operator source finish coefficient := by
  rw [← sameOperator, ← sameSource, ← sameFinish, ← sameCoefficient]
  exact action.law

private def action_from_affine_law {ctx : RuntimeCtx .quantum} {width active : Nat}
    {ports : Ports ctx width active} {Reference : Register}
    (geometry : AffinePhaseGeometry ports Reference)
    (paid : Store ctx) (bits : Bits active)
    (operator : HilbertOperator (ctx.register.prod Reference))
    (law : PointColumnAction operator geometry.initial
      (clearMeasuredDigit ports Reference geometry.released.native)
      (native_paid_phase_coefficient ports geometry paid bits)) :=
  @measured_action_proof (ctx.register.prod Reference) operator geometry.initial
    (clearMeasuredDigit ports Reference geometry.released.native)
    (native_paid_phase_coefficient ports geometry paid bits) law

private def AffineNativeActionLaw {ctx : RuntimeCtx .quantum} {width active : Nat}
    {ports : Ports ctx width active} {Reference : Register}
    (geometry : AffinePhaseGeometry ports Reference) (paid : Store ctx) (bits : Bits active)
    (operator : HilbertOperator (ctx.register.prod Reference)) : Prop :=
  PointColumnAction operator geometry.initial
    (clearMeasuredDigit ports Reference geometry.released.native)
    (native_paid_phase_coefficient ports geometry paid bits)

private def scheduled_path_phase_from_measured_law
    {ctx : RuntimeCtx .quantum} {width active : Nat} {Entry Mask : Type}
    (ports : Ports ctx width active) (capacity : Nat) (position : Fin (completedWindowCount width))
    (cuts : ScheduledPhasePorts capacity position ports) (Reference : Register)
    {operator : Entry → Mask × Bits active → HilbertOperator (ctx.register.prod Reference)}
    {returned : Entry → Mask × Bits active → Store ctx}
    (operators : PathKernelOperatorTransport operator)
    (stores : ScheduledPaidStoreReadback returned)
    (entry : Entry) (mask : Mask × Bits active) (original nativePaid : Store ctx)
    (nativeOperator : HilbertOperator (ctx.register.prod Reference))
    (record : ScheduledPathNativeRecordAgreement (operators.raw entry mask) nativeOperator
      (stores.paid entry mask) nativePaid (stores.writeOutcome (stores.paid entry mask) mask)
      (outcomeStore active ports (stores.paid entry mask) mask.2))
    (geometry : AffinePhaseGeometry ports Reference)
    (kept : ScheduledPathProtectedReads ports original (stores.paid entry mask))
    (law : AffineNativeActionLaw geometry nativePaid mask.2 nativeOperator) :=
  let chosen := action_from_affine_law geometry nativePaid mask.2 nativeOperator law
  let packed := @pack_scheduled_path_paid_native_readout_input _ _ chosen kept
  @scheduled_path_phase_from_record_agreement ctx width active Entry Mask ports capacity
    position cuts Reference operator returned operators stores entry mask original nativePaid
    nativeOperator record packed geometry rfl rfl rfl rfl

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
