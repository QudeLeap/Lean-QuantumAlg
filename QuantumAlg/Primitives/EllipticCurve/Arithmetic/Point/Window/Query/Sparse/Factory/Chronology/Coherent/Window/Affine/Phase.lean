/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Exit
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.ChronologicalPhaseColumn
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Source

/-! # The actual released point column advances the phase on the same paid record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence Window.Source
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth

noncomputable section

private def attach_released_measured_column
    {ctx : RuntimeCtx .quantum} {total active : Nat} (ports : Ports ctx total active)
    (Reference : Register) (operator : HilbertOperator (ctx.register.prod Reference))
    (original paid returned : Store ctx) (outcome digit : Bits active) (source : Branch total)
    (start within released next : (ctx.register.prod Reference).Index) (arithmetic : ℂ)
    (lengths : RetainedWindowLengths ports)
    (record : RetainedPhaseRecord ports original paid returned outcome digit source)
    (observed : (bankCoordinates ports.wires ports.qubits within.1).1 = digit)
    (cleared : clearMeasuredDigit ports Reference within = released)
    (current : released = next) :=
  let check := measured_chronological_phase_column ports Reference operator original paid
    returned outcome digit source start within next arithmetic lengths record
  fun actual =>
    let measured := @MeasuredColumnLabel.mk ctx total active ports Reference operator paid
      outcome digit start within next arithmetic observed (cleared.trans current) actual
    PLift.up (check measured)

private structure AffineEgressColumns {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (Reference : Register) (seedDigit : Bits active) where
  native : (ctx.register.prod Reference).Index
  released : (ctx.register.prod Reference).Index
  nativeDigit : (bankCoordinates ports.wires ports.qubits native.1).1 = seedDigit
  cleared : clearMeasuredDigit ports Reference native = released

private def affine_egress_columns {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low)) (Reference : Register)
    (scope : outer.register.prod Reference =
      (sparseSeededContext outer capacity high low).register.prod Reference)
    (fed native : PaidNativeIndex outer capacity high low Reference) (raw : Raw capacity)
    (geometry : OriginalAffineEgress bank ports Reference scope fed native raw) :=
  let basis := cast (congrArg Register.Index scope.symm) native
  let placed := sparseSeedBoundaryPorts (capacity := capacity) (high := high) (low := low) ports
  let seedDigit := (bankCoordinates placed.wires placed.qubits fed.1).1
  let released := bank_source_basis bank Reference raw fed.2
  let clear := show clearMeasuredDigit ports Reference basis = released from geometry.2
  @AffineEgressColumns.mk outer total (seedActiveWidth high low) ports Reference seedDigit
    basis released geometry.1 clear

private structure PaidAffinePhaseData {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (Reference : Register) where
  operator : HilbertOperator (ctx.register.prod Reference)
  original : Store ctx
  paid : Store ctx
  returned : Store ctx
  outcome : Bits active
  digit : Bits active
  source : Branch total
  start : (ctx.register.prod Reference).Index
  next : (ctx.register.prod Reference).Index
  arithmetic : ℂ
  lengths : RetainedWindowLengths ports
  record : RetainedPhaseRecord ports original paid returned outcome digit source

private def phase_from_released_columns {ctx : RuntimeCtx .quantum} {total active : Nat}
    {ports : Ports ctx total active} {Reference : Register}
    (phase : PaidAffinePhaseData ports Reference) {seedDigit : Bits active}
    (columns : AffineEgressColumns ports Reference seedDigit)
    (selected : seedDigit = phase.digit) (remaining : columns.released = phase.next) :=
  let observed := columns.nativeDigit.trans selected
  @attach_released_measured_column ctx total active ports Reference phase.operator
    phase.original phase.paid phase.returned phase.outcome phase.digit phase.source
    phase.start columns.native columns.released phase.next phase.arithmetic phase.lengths
    phase.record observed columns.cleared remaining

private def paid_affine_egress_phase
    {params : Arithmetic.Sparse.Parameters} {capacity rowCount high low total : Nat}
    {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low)) (Reference : Register)
    (scope : outer.register.prod Reference =
      (sparseSeededContext outer capacity high low).register.prod Reference)
    (fed native : PaidNativeIndex outer capacity high low Reference)
    (raw : Raw capacity) (phase : PaidAffinePhaseData ports Reference)
    (geometry : OriginalAffineEgress bank ports Reference scope fed native raw)
    (selected :
      let placed := sparseSeedBoundaryPorts (capacity := capacity) (high := high) (low := low) ports
      (bankCoordinates placed.wires placed.qubits fed.1).1 = phase.digit)
    (remaining : bank_source_basis bank Reference raw fed.2 = phase.next) :=
  let columns := affine_egress_columns bank ports Reference scope fed native raw geometry
  phase_from_released_columns phase columns selected remaining

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
