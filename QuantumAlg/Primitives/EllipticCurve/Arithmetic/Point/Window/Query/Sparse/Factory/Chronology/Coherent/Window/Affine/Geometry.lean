/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Exit
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.ScopedChoice

/-! # The two actual lexical releases emit the next affine label with the same selected digit -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence ClassicalRoutines.EllipticCurve Window.Source
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def exact_original_affine_geometry {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total scalarWidth : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (positions : ∀ bit, ports.wires bit = commonWindowWire bank bit)
    {S Rest : Register}
    (partition : S.Index ≃ (Qubits (seedActiveWidth high low)).Index × Rest.Index)
    (services : ClassicalOracleModel) (Reference : Register)
    (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (reference : (S.prod Reference).Index) :=
  let R := S.prod Reference
  let scope := paid_inserted_frame_register (outer := outer) (capacity := capacity)
    (high := high) (low := low) services R
  let physical := (bankTerminalColumnData bank).physical
  let moved := sparseSeedBoundaryPorts (capacity := capacity) (high := high) (low := low) ports
  let words := current_original_words data
  let fed := affine_fed_basis bank ports partition Reference data reference
  let complement := original_fed_seed_complement physical moved partition Reference
    words.1 words.2 reference
  PLift.up (release_original_affine_geometry bank ports positions services R scope data.witness
    data.offset data.branch data.position fed words.1 words.2 complement.down)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
