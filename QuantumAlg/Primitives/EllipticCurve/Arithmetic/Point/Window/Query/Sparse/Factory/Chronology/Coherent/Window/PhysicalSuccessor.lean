/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Bank.ReadoutGeometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Bank.Basis
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.SelectedReadout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Column

/-! # The actual outer measurement restores the next original affine basis and the same source -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence ClassicalRoutines.EllipticCurve Window.Source
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma actual_readout_column_with_label {ctx : RuntimeCtx .quantum}
    {total active : Nat} (ports : Ports ctx total active) (Reference : Register)
    (operator : HilbertOperator (ctx.register.prod Reference))
    (prepared : Store ctx) (outcome digit : Bits active)
    (first prior next : (ctx.register.prod Reference).Index) (arithmetic : ℂ)
    (actualDigit : (bankCoordinates ports.wires ports.qubits prior.1).1 = digit)
    (actualLabel : clearMeasuredDigit ports Reference prior = next)
    (measured : PointColumnAction operator first (clearMeasuredDigit ports Reference prior)
      (arithmetic * measuredWindowScalar ports prepared outcome
        (bankCoordinates ports.wires ports.qubits prior.1).1)) :
    PointColumnAction operator first next
      (arithmetic * measuredWindowScalar ports prepared outcome digit) := by
  have scalar := congrArg (fun bits => arithmetic *
    measuredWindowScalar ports prepared outcome bits) actualDigit
  exact (congrArg₂ (PointColumnAction operator first) actualLabel scalar).mp measured

private def reposition_measured_successor
    {outer : RuntimeCtx .quantum} {capacity high low total : Nat}
    (ports : Ports outer total (seedActiveWidth high low))
    (services : ClassicalOracleModel) (Reference : Register)
    (scope : outer.register.prod Reference =
      (sparseSeededContext outer capacity high low).register.prod Reference)
    (successor : ((sparseSeededContext outer capacity high low).register.prod Reference).Index)
    (last : (outer.register.prod Reference).Index) (digit : Bits (seedActiveWidth high low)) :=
  let copied := sparseSeedBoundaryPorts (capacity := capacity) (high := high) (low := low) ports
  let next := cast (congrArg Register.Index scope) last
  let geometry := scoped_bank_readout_geometry ports services Reference scope
  fun (seen : (bankCoordinates copied.wires copied.qubits successor.1).1 = digit)
      (cleared : clearMeasuredDigit copied Reference successor = next) =>
    geometry successor last digit seen cleared

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
