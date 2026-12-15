/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Actual
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.GeometryAt
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Prefix
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Cut
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Seed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Source.Advance
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Pop.Physical

/-! # The bank, physical ports, and coordinates at the original indexed retry cut -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private structure RetryNativeColumnInputs (params : Arithmetic.Sparse.Parameters)
    (capacity total before later : Nat) (outer : RuntimeCtx .quantum) (Source : Register) where
  rows : Nat
  high : Nat
  low : Nat
  bank : BankScopeProgramData params capacity rows high low outer
  ports : Ports outer total (seedActiveWidth high low)
  scratch : CWriteRef outer (.finite 2)
  coordinates : Source.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index

private def bind_retry_native_column_inputs {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low total before later : Nat} {outer : RuntimeCtx .quantum}
    {Source : Register} (bank : BankScopeProgramData params capacity rows high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2))
    (coordinates : Source.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index) :
    RetryNativeColumnInputs params capacity total before later outer Source :=
  @RetryNativeColumnInputs.mk params capacity total before later outer Source rows high low
    bank ports scratch coordinates

private def retry_native_column_inputs_at (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
    (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (odd : Arithmetic.Sparse.modulus params % 2 = 1)
    (nontrivial : 1 < Arithmetic.Sparse.modulus params)
    (position : ChronologicalPosition scalarWidth) :
    let total := Nat.add scalarWidth 4
    RetryNativeColumnInputs params capacity total (windowSourceStart position)
      (windowSourceLater position) (RetryContext base capacity scalarWidth empty)
      (PairedWindowSource total) :=
  let total := Nat.add scalarWidth 4
  let cut := @chronologicalIndex total position
  let outer := RetryContext base capacity scalarWidth empty
  let bank := retry_affine_bank base capacity scalarWidth empty params within odd nontrivial
    position
  let ports := retry_affine_ports base capacity scalarWidth empty params within odd nontrivial
    position
  let scratch := retryResetResult base capacity scalarWidth empty
  let coordinates := @chronologicalCutCoordinates total capacity position
  @bind_retry_native_column_inputs params capacity _ (cut.queryHighRemaining capacity)
    (cut.queryLowWidth capacity) total (windowSourceStart position) (windowSourceLater position)
    outer (PairedWindowSource total) bank ports scratch coordinates

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
