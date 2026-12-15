/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Phase.Geometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.MeasuredColumnNormal

/-! # Exact measured phase over the actual paid affine geometry -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] raw_fed_measured_window_blocks raw_fed_bank_partition_blocks
  bank_source_basis measuredWindowScalar

private lemma align_measured_action {R : Register}
    (actual : MeasuredActionProof R)
    {operator : HilbertOperator R} {first last : R.Index} {coefficient : ℂ}
    (sameOperator : actual.operator = operator) (sameStart : actual.start = first)
    (sameStop : actual.stop = last) (sameWeight : actual.coefficient = coefficient) :
    PointColumnAction operator first last coefficient := by
  rw [← sameOperator, ← sameStart, ← sameStop, ← sameWeight]
  exact actual.law

private def measured_action_at_phase_record
    {ctx : RuntimeCtx .quantum} {total active : Nat}
    {ports : Ports ctx total active} {Reference : Register}
    (phase : PaidAffinePhaseData ports Reference) {seedDigit : Bits active}
    (columns : AffineEgressColumns ports Reference seedDigit)
    (actual : MeasuredActionProof (ctx.register.prod Reference)) :=
  let terminal := clearMeasuredDigit ports Reference columns.native
  let observed := (bankCoordinates ports.wires ports.qubits columns.native.1).1
  let scalar := measuredWindowScalar ports phase.paid phase.outcome observed
  let align := @align_measured_action (ctx.register.prod Reference) actual
    phase.operator phase.start terminal (phase.arithmetic * scalar)
  fun hOperator hStart hStop hWeight =>
    PLift.up (align hOperator hStart hStop hWeight)

private def apply_certified_affine_phase {Column : Prop} {Result : Type}
    (advance : Column → Result) (column : PLift Column) : Result :=
  advance column.down

private def phase_with_measured_geometry
    {ctx : RuntimeCtx .quantum} {total active : Nat} {ports : Ports ctx total active}
    {Reference : Register} (geometry : AffinePhaseGeometry ports Reference)
    (record : PaidAffinePhaseData ports Reference)
    (digit : geometry.chosen = record.digit) (after : geometry.final = record.next) :=
  let columns := geometry.released
  let phase := phase_from_released_columns record columns (geometry.seesDigit.trans digit)
    (geometry.reaches.trans after)
  let checked := measured_action_at_phase_record record columns
  fun measured operator initial final weight =>
    apply_certified_affine_phase phase (checked measured operator initial final weight)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
