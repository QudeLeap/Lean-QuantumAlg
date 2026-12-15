/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Paid.NativeReadoutInput
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Paid.Phase.FromNativeAction
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Record.Agreement
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Phase.At.Suffix

/-! # The same paid record yields both its scheduled cut phase and suffix law -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source
open QuantumAlg.EllipticCurve.FullRange

noncomputable section

private def native_paid_phase_coefficient
    {ctx : RuntimeCtx .quantum} {width active : Nat} {Reference : Register}
    (ports : Ports ctx width active) (geometry : AffinePhaseGeometry ports Reference)
    (paid : Store ctx) (readout : Bits active) : ℂ :=
  geometry.amplitude * measuredWindowScalar ports paid readout
    (bankCoordinates ports.wires ports.qubits geometry.released.native.1).1

private def phase_of_record_and_readout {ctx : RuntimeCtx .quantum} {R : Register}
    {raw native : HilbertOperator R} {paid paidAtAction written expected : Store ctx}
    {kept : Prop} {P : MeasuredActionProof R → Prop}
    (record : ScheduledPathNativeRecordAgreement raw native paid paidAtAction written expected)
    (packed : ScheduledPathPaidNativeReadoutInput R kept)
    (consume : raw = native → paid = paidAtAction → written = expected →
      ∀ action, kept → P action) : PLift (P packed.action) :=
  @PLift.up _ (consume record.operator record.paid record.write packed.action packed.protectedReads)

private def phase_of_action_at_geometry
    {P Q S T Y : Prop} (phase : P → Q → S → T → Y)
    (first : P) (second : Q) (third : S) (fourth : T) :=
  @PLift.up _ (phase first second third fourth)

-- The phase elaborates with the recorded operator, paid Store and write at the same mask.
private def scheduled_path_phase_from_record_agreement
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
    (packed : ScheduledPathPaidNativeReadoutInput (ctx.register.prod Reference)
      (ScheduledPathProtectedReads ports original (stores.paid entry mask)))
    (geometry : AffinePhaseGeometry ports Reference) :=
  let read := @scheduled_path_paid_phase_from_native_action ctx width active Entry Mask
    ports capacity position cuts Reference operator returned operators stores entry mask original
    nativePaid nativeOperator
  let certificate := phase_of_record_and_readout record packed read
  phase_of_action_at_geometry (certificate.down geometry)

private lemma scheduled_path_cut_relabel_basis
    {ctx : RuntimeCtx .quantum} {width : Nat} {R : Register}
    {references : BitPosition width → CWriteRef ctx (.finite 2)} {position : Nat}
    {original returned : Store ctx} {source : Branch width}
    {operator : HilbertOperator R} {actualStart actualEnd nextStart nextEnd : R.Index}
    {arithmetic : ℂ}
    (first : actualStart = nextStart) (last : actualEnd = nextEnd)
    (phase : ScheduledPathCutPhase references position original returned source operator
      actualStart actualEnd arithmetic) :
    ScheduledPathCutPhase references position original returned source operator
      nextStart nextEnd arithmetic := by
  subst nextStart
  subst nextEnd
  exact phase

private def scheduled_path_joined_phase_at_suffix
    {ctx : RuntimeCtx .quantum} {width : Nat} {R : Register}
    (references : BitPosition width → CWriteRef ctx (.finite 2))
    (source : Branch width) (entry returned : Store ctx)
    (index : WindowIndex width) (rest : List (WindowIndex width))
    (scheduled : ScheduledSuffix (index :: rest))
    (basis : Nat → R.Index) (operator : HilbertOperator R) (arithmetic : ℂ)
    (legal : Store ctx → Prop) (retained : legal returned)
    (actualStart actualEnd : R.Index)
    (first : actualStart = basis (positionForWindowIndex index).val)
    (last : actualEnd = basis ((positionForWindowIndex index).val + 1))
    (phase : ScheduledPathCutPhase references (positionForWindowIndex index).val entry returned
      source operator actualStart actualEnd arithmetic) :=
  let certified := scheduled_path_cut_relabel_basis first last phase
  recorded_scheduled_phase_for_suffix references source entry returned index rest scheduled
    basis operator arithmetic legal retained certified

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
