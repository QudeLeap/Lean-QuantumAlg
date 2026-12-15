/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.FedFacts
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Paid.Row.Action
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Division.Separation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Paired.At
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.RawNative
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Initial.Prepared
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Bank
import QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source.Index
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.SelectedStoreRead
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Head.Shape
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Head.Row
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.RowProof

/-! # The affine mark uses the exact source basis at the paid head -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence ClassicalAlgorithms.Modular Window.Source
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)

private def affine_head_saved_label_register (scalarWidth : Nat)
    (position : ChronologicalPosition scalarWidth) : Register :=
  let total := Nat.add scalarWidth 4
  let before := @windowSourceStart total position
  let later := @windowSourceLater total position
  sourceSavedRegister before later

private def literal_affine_head_basis (external : Reference.Index) :=
  let position := @OriginalAffineColumnInputs.position params capacity scalarWidth data
  let total := Nat.add scalarWidth 4
  let saved := affine_head_saved_label_register scalarWidth position
  let ctx := chronologicalRetainedContext base capacity scalarWidth empty
  let bank := affine_head_bank_shape base capacity scalarWidth empty params within odd
    nontrivial position
  let ports := affine_head_ports_shape base capacity scalarWidth empty params within odd
    nontrivial position
  let part := affine_head_partition_shape capacity scalarWidth position
  let reference := original_affine_cut_reference data Reference external
  @affine_fed_basis params capacity (affineHeadRows scalarWidth)
    (affineHeadHigh capacity scalarWidth position) (affineHeadLow capacity scalarWidth position)
    total scalarWidth ctx bank ports (PairedWindowSource total) saved part Reference data reference

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
