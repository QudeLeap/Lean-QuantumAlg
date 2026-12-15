/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Payload
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Measured.Geometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.PhaseFold
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.PhaseFamily

/-! # The actual paid affine phase as a measured-column certificate -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] raw_fed_measured_window_blocks raw_fed_bank_partition_blocks
  bank_source_basis measuredWindowScalar

private structure MeasuredAffineCertificate (register : Register) where
  operator : HilbertOperator register
  start : register.Index
  measuredTarget : register.Index
  next : register.Index
  weight : ℂ
  arithmetic : ℂ
  incoming : ℂ
  outgoing : ℂ
  phase :
    PointColumnAction operator start measuredTarget weight →
      PLift (ColumnPhaseLaw operator start next arithmetic incoming outgoing)

private def paid_affine_phase_law
    {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (Reference : Register)
    (geometry : AffinePhaseGeometry ports Reference) {measured : Bits active}
    (original : Store ctx) (stores : PaidPhaseStores ports measured)
    (operator : HilbertOperator (ctx.register.prod Reference))
    (record : RetainedPhaseRecord ports original stores.paid stores.returned measured
      geometry.chosen geometry.source) :=
  let paid := @paid_affine_data_from_phase_store ctx total active ports Reference geometry
    measured original stores operator (PLift.up record)
  let columns := geometry.released
  phase_from_released_columns paid columns geometry.seesDigit geometry.reaches

private def affine_basis_and_weight {ctx : RuntimeCtx .quantum} {total active : Nat}
    {ports : Ports ctx total active} {Reference : Register}
    (geometry : AffinePhaseGeometry ports Reference) {measured : Bits active}
    (stores : PaidPhaseStores ports measured) : (ctx.register.prod Reference).Index × ℂ :=
  let columns := geometry.released
  let digit := (bankCoordinates ports.wires ports.qubits columns.native.1).1
  let target := clearMeasuredDigit ports Reference columns.native
  (target, geometry.amplitude * measuredWindowScalar ports stores.paid measured digit)

private def affine_retained_phases {ctx : RuntimeCtx .quantum} {total active : Nat}
    {ports : Ports ctx total active} {Reference : Register}
    (geometry : AffinePhaseGeometry ports Reference) (original returned : Store ctx) : ℂ × ℂ :=
  let length := geometry.lengths
  (commonRetainedPhase ports.results length.before length.beforeBound original geometry.source,
    commonRetainedPhase ports.results length.after length.afterBound returned geometry.source)

private def measured_affine_phase_certificate
    {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (Reference : Register)
    (geometry : AffinePhaseGeometry ports Reference) {measured : Bits active}
    (original : Store ctx) (stores : PaidPhaseStores ports measured)
    (operator : HilbertOperator (ctx.register.prod Reference))
    (record : RetainedPhaseRecord ports original stores.paid stores.returned measured
      geometry.chosen geometry.source) : MeasuredAffineCertificate (ctx.register.prod Reference) :=
  let build := @MeasuredAffineCertificate.mk (Register.prod ctx.register Reference)
  let verified := @paid_affine_phase_law ctx total active ports Reference geometry
    measured original stores operator record
  let basis := affine_basis_and_weight geometry stores
  let phases := affine_retained_phases geometry original stores.returned
  build operator geometry.initial basis.1 geometry.final basis.2 geometry.amplitude phases.1
    phases.2 verified

private def phase_of_native_measured_column {R : Register}
    (phase : MeasuredAffineCertificate R) (native : MeasuredActionProof R)
    (operator : native.operator = phase.operator) (start : native.start = phase.start)
    (stop : native.stop = phase.measuredTarget) (weight : native.coefficient = phase.weight) :=
  phase.phase (align_measured_action native operator start stop weight)

private abbrev measured_affine_certificate_build
    {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (Reference : Register)
    (geometry : AffinePhaseGeometry ports Reference) :
    PaidAffineMaskBuilder ports Reference geometry
      (MeasuredAffineCertificate (ctx.register.prod Reference)) := by
  intro measured original stores operator record
  let construct := @measured_affine_phase_certificate ctx total active ports Reference geometry
  exact @construct measured original stores operator record.down

private abbrev RetainedCertificateGeometry {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low total start : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low ctx)
    (fit : start + seedActiveWidth high low ≤ total) (sourceRegister reference : Register) :=
  let ports := retainedWindowPorts bank total start fit
  let paired := Register.prod sourceRegister reference
  AffinePhaseGeometry ports paired

private def affine_geometry_incoming_phase {ctx : RuntimeCtx .quantum}
    {total active : Nat} {ports : Ports ctx total active} {Reference : Register}
    (geometry : AffinePhaseGeometry ports Reference) (original : Store ctx) : Complex :=
  let lengths := geometry.lengths
  commonRetainedPhase ports.results lengths.before lengths.beforeBound original geometry.source

private def paid_window_phase_certificate {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low total start before later : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low ctx)
    (fit : Nat.le (Nat.add start (seedActiveWidth high low)) total) {S : Register}
    (coordinates : S.Index ≃
      (Qubits (Nat.add before (Nat.add (seedActiveWidth high low) later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type}
    [historyFinite : Fintype History]
    (state : State (RetainedReadoutCtx ctx total) (S.prod Reference)
      (services.HiddenState × History))
    (clear : RetainedReadoutClear bank fit state)
    (geometry : @RetainedCertificateGeometry params capacity rows high low total start ctx
      bank fit S Reference) :=
  let ports := retainedWindowPorts bank total start fit
  let assemble := @measured_affine_certificate_build (RetainedReadoutCtx ctx total) total
    (seedActiveWidth high low) ports (Register.prod S Reference) geometry
  let result := MeasuredAffineCertificate
    (Register.prod (RetainedReadoutCtx ctx total).register (Register.prod S Reference))
  let observe := @paid_affine_phase_payload params capacity rows high low total
    start before later ctx bank fit S coordinates services environment spec Reference History
    historyFinite state clear geometry result
  observe assemble

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
