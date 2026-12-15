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
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Head.Label
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Head.Record

/-! # The actual paid head record certifies the original affine input to the measured arithmetic -/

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
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)
  {History : Type} [Fintype History]
  (state : RetainedPairedState base capacity scalarWidth empty services Reference History)

private def original_affine_column_mark :=
  let position := data.position
  let bank := affine_head_bank_shape base capacity scalarWidth empty params within odd
    nontrivial position
  let mark := certify_paid_terminal_row bank data
  mark rfl rfl

private def marked_actual_affine_head_row
    (clear : PairedWindowClearAt base capacity scalarWidth empty params within odd nontrivial
      services Reference state data.position) (external : Reference.Index)
    (entry : AffinePointNativeRecord
      (outer := chronologicalRetainedContext base capacity scalarWidth empty) services History) :=
  let facts := actual_scheduled_affine_fed_facts base capacity scalarWidth empty params within odd
    nontrivial Reference data external
  let mark := original_affine_column_mark base capacity scalarWidth empty params within odd
    nontrivial data
  let store := literal_affine_head_record_store base capacity scalarWidth empty params within
    odd nontrivial services environment Reference data state clear entry
  let fed := literal_affine_head_basis base capacity scalarWidth empty params within odd
    nontrivial Reference data external
  let certify := mark store
  fun row =>
    let atBasis := certify row fed.1
    atBasis facts.1.down facts.2.down

private def actual_affine_paid_head_domain
    (clear : PairedWindowClearAt base capacity scalarWidth empty params within odd nontrivial
      services Reference state data.position) (external : Reference.Index)
    (entry : AffinePointNativeRecord
      (outer := chronologicalRetainedContext base capacity scalarWidth empty) services History) :=
  let paid := actual_affine_row_value_at_entry base capacity scalarWidth empty params within odd
    nontrivial services environment Reference data state clear entry
  let checked := checked_original_affine_input base capacity scalarWidth empty params within odd
    nontrivial services data entry
  let mark := marked_actual_affine_head_row base capacity scalarWidth empty params within odd
    nontrivial services environment Reference data state clear external entry
  certify_measured_row_domain checked paid mark

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
