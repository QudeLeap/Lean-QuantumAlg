/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.AlignedColumn
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Paid.Phase.AtEntry

/-! # Feed the existing native action and same protected reads to the original phase reader -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source
open QuantumAlg.EllipticCurve.FullRange

noncomputable section

private def alignedStart {ctx : RuntimeCtx .quantum} {width active : Nat}
    {ports : Ports ctx width active} {reference : Register}
    (geometry : AffinePhaseGeometry ports reference)
    (action : MeasuredActionProof (ctx.register.prod reference)) : Prop :=
  action.start = geometry.initial

private def alignedStop {ctx : RuntimeCtx .quantum} {width active : Nat}
    {ports : Ports ctx width active} {reference : Register}
    (geometry : AffinePhaseGeometry ports reference)
    (action : MeasuredActionProof (ctx.register.prod reference)) : Prop :=
  action.stop = clearMeasuredDigit ports reference geometry.released.native

private def alignedCoefficient {ctx : RuntimeCtx .quantum} {width active : Nat}
    {ports : Ports ctx width active} {reference : Register}
    (geometry : AffinePhaseGeometry ports reference) (paid : Store ctx) (bits : Bits active)
    (action : MeasuredActionProof (ctx.register.prod reference)) : Prop :=
  action.coefficient = geometry.amplitude * measuredWindowScalar ports paid bits
    (bankCoordinates ports.wires ports.qubits geometry.released.native.1).1

private def alignedLabel {ctx : RuntimeCtx .quantum} {width active : Nat}
    {ports : Ports ctx width active} {reference : Register}
    (geometry : AffinePhaseGeometry ports reference)
    (operator : HilbertOperator (ctx.register.prod reference)) (paid : Store ctx)
    (readout : Bits active) : Prop :=
  MeasuredColumnLabel ports reference operator paid readout geometry.chosen geometry.initial
    geometry.released.native geometry.final geometry.amplitude

private lemma native_label {ctx : RuntimeCtx .quantum} {width active : Nat}
    {ports : Ports ctx width active} {reference : Register}
    (geometry : AffinePhaseGeometry ports reference) (readout : Bits active)
    (action : MeasuredActionProof (ctx.register.prod reference))
    (operator : HilbertOperator (ctx.register.prod reference)) (paid : Store ctx)
    (actualOperator : action.operator = operator)
    (actualStart : alignedStart geometry action) (actualStop : alignedStop geometry action)
    (actualCoefficient : alignedCoefficient geometry paid readout action) :
    alignedLabel geometry operator paid readout :=
  @measured_column_of_aligned_native_action ctx width active ports reference geometry
    operator paid readout action actualOperator actualStart actualStop actualCoefficient

private lemma aligned_label_at_read {ctx : RuntimeCtx .quantum} {width active : Nat}
    {ports : Ports ctx width active} {reference : Register}
    (geometry : AffinePhaseGeometry ports reference) (readout : Bits active)
    (operator raw : HilbertOperator (ctx.register.prod reference)) (paid original : Store ctx)
    (same : raw = operator) (read : original = paid)
    (label : alignedLabel geometry operator paid readout) :
    alignedLabel geometry raw original readout :=
  same.symm ▸ read.symm ▸ label

private def cutAtGeometry {ctx : RuntimeCtx .quantum} {width active : Nat}
    {ports : Ports ctx width active} {reference : Register}
    (geometry : AffinePhaseGeometry ports reference)
    (position : Nat) (original returned : Store ctx)
    (operator : HilbertOperator (ctx.register.prod reference)) : Prop :=
  @ScheduledPathCutPhase ctx width (ctx.register.prod reference) ports.results position
    original returned geometry.source operator geometry.initial geometry.final geometry.amplitude

section PaidAction

variable {ctx : RuntimeCtx .quantum} {width active : Nat} {Entry Mask : Type}
    (ports : Ports ctx width active) (capacity : Nat) (position : Fin (completedWindowCount width))
      (cuts : ScheduledPhasePorts capacity position ports) (Reference : Register)
      {operator : Entry → Mask × Bits active → HilbertOperator (ctx.register.prod Reference)}
      {returned : Entry → Mask × Bits active → Store ctx}
      (operators : PathKernelOperatorTransport operator)
      (stores : ScheduledPaidStoreReadback returned)
  (entry : Entry) (mask : Mask × Bits active) (original nativePaid : Store ctx)
  (nativeOperator : HilbertOperator (ctx.register.prod Reference))
  (rawAgreement : operators.raw entry mask = nativeOperator)
      (paidAgreement : stores.paid entry mask = nativePaid)
  (write : stores.writeOutcome (stores.paid entry mask) mask =
        outcomeStore active ports (stores.paid entry mask) mask.2)
  (action : MeasuredActionProof (ctx.register.prod Reference))
      (protection : ScheduledPathProtectedReads ports original (stores.paid entry mask))
  (geometry : AffinePhaseGeometry ports Reference)
  (actualOperator : action.operator = nativeOperator)
  (actualStart : alignedStart geometry action)
  (actualStop : alignedStop geometry action)
  (actualCoefficient : alignedCoefficient geometry nativePaid mask.2 action)

include cuts write protection in
private lemma scheduled_phase_at_label
    (column : @alignedLabel ctx width active ports Reference geometry (operators.raw entry mask)
      (stores.paid entry mask) mask.2) :
    @cutAtGeometry ctx width active ports Reference geometry position.val original
      (returned entry mask) (operator entry mask) :=
  let native := @AffineEgressColumns.native ctx width active ports Reference
    (@AffinePhaseGeometry.nativeDigit ctx width active ports Reference geometry)
    (@AffinePhaseGeometry.released ctx width active ports Reference geometry)
  @scheduled_path_paid_phase_at_entry ctx width active Entry Mask ports capacity position cuts
    Reference operator returned operators stores entry mask original
    (@AffinePhaseGeometry.chosen ctx width active ports Reference geometry)
    (@AffinePhaseGeometry.source ctx width active ports Reference geometry)
    write protection
    (@AffinePhaseGeometry.chosenPrefix ctx width active ports Reference geometry)
    (@AffinePhaseGeometry.initial ctx width active ports Reference geometry) native
    (@AffinePhaseGeometry.final ctx width active ports Reference geometry)
    (@AffinePhaseGeometry.amplitude ctx width active ports Reference geometry) column

include cuts rawAgreement paidAgreement write protection actualOperator actualStart actualStop
  actualCoefficient in
private lemma scheduled_path_paid_phase_from_native_action :
    @cutAtGeometry ctx width active ports Reference geometry position.val original
      (returned entry mask) (operator entry mask) :=
  let observed := @native_label ctx width active ports Reference geometry mask.2 action
    nativeOperator nativePaid actualOperator actualStart actualStop actualCoefficient
  let column := @aligned_label_at_read ctx width active ports Reference geometry mask.2
    nativeOperator (operators.raw entry mask) nativePaid (stores.paid entry mask)
    rawAgreement paidAgreement observed
  @scheduled_phase_at_label ctx width active Entry Mask ports capacity position cuts Reference
    operator returned operators stores entry mask original write protection geometry column

end PaidAction

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
