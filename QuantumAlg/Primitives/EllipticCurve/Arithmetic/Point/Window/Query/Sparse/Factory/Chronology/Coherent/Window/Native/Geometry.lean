/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.PhysicalSuccessor

/-! # The positioned actual fed arithmetic returns its own cleared next point -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence ClassicalRoutines.EllipticCurve Window.Source
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private def arithmetic_successor_at_paid_scope
    {params : Arithmetic.Sparse.Parameters} {capacity rowCount high low total scalarWidth : Nat}
    {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (positions : ∀ bit, ports.wires bit = commonWindowWire bank bit)
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (position : ChronologicalPosition scalarWidth)
    (Reference : Register)
    (fed : ((sparseSeededContext outer capacity high low).register.prod Reference).Index)
    (input numerator : Fin (2 ^ capacity))
    (compatible :
      let moved := sparseSeedBoundaryPorts (capacity := capacity) (high := high) (low := low) ports
      SamePlacedSeedComplement (bankTerminalColumnData bank).physical moved input numerator
        fed.1) :=
  let physical := (bankTerminalColumnData bank).physical
  let selected := sparseSeedBoundaryPorts (capacity := capacity) (high := high) (low := low) ports
  let ready := actual_window_scope_digit bank ports positions
  positioned_cleared_successor physical bank.stream bank.bounded selected ready
    witness offset branch position Reference fed input numerator compatible

private def arithmetic_successor_lexical_egress
    {params : Arithmetic.Sparse.Parameters} {capacity rowCount high low total : Nat}
    {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (services : ClassicalOracleModel) (Reference : Register)
    (scope : outer.register.prod Reference =
      (sparseSeededContext outer capacity high low).register.prod Reference)
    (fed next : ((sparseSeededContext outer capacity high low).register.prod Reference).Index)
    (raw : Raw capacity) :=
  let inner := sparseSeedBoundaryPorts (capacity := capacity) (high := high) (low := low) ports
  let label := bank_source_basis bank Reference raw fed.2
  let read (basis : ((sparseSeededContext outer capacity high low).register.prod
    Reference).Index) :=
    (bankCoordinates inner.wires inner.qubits basis.1).1
  let target := cast (congrArg Register.Index scope) label
  let release := reposition_measured_successor ports services Reference scope next label (read fed)
  fun (measured : read next = read fed)
      (cleared : clearMeasuredDigit inner Reference next = target) => release measured cleared

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
