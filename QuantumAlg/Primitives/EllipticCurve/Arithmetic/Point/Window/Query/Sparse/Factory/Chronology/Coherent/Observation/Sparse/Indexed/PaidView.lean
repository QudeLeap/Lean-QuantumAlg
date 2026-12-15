/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Reader
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Retagged.Reads
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Scheduled.Pair
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.RawNative

/-! # The real measured mask preserves the reader of the scheduled paid rows -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def observation_with_named_paid_reader {ctx : RuntimeCtx .quantum} {R : Register}
    {Row Value : Type} {raw : Row → Store ctx → Value} {entry : Store ctx}
    (view : RetaggedObservationWithReads R raw entry)
    (read : Row → Store ctx → Value)
    (same : ∀ row store, raw row store = read row store) :
    RetaggedObservationWithReads R read entry :=
  let observation := view.observation
  let held (row : Row) : read row observation.returned = read row entry :=
    ((same row observation.returned).symm.trans (view.retained row)).trans (same row entry)
  @RetaggedObservationWithReads.mk ctx R Row Value read entry observation held

private def recorded_windows_with_named_reader {Entry Mask : Type}
    {ctx : RuntimeCtx .quantum} {R : Register} {Row Value : Type}
    {raw : Row → Store ctx → Value} {original : Entry → Store ctx}
    (measured : ∀ entry (_mask : Mask), RetaggedObservationWithReads R raw (original entry))
    (read : Row → Store ctx → Value)
    (same : ∀ row store, raw row store = read row store) :=
  fun entry mask => observation_with_named_paid_reader (measured entry mask) read same

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
    (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (odd : Arithmetic.Sparse.modulus params % 2 = 1)
    (nontrivial : 1 < Arithmetic.Sparse.modulus params)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)
  (index : WindowIndex (Nat.add scalarWidth 4))
  {History : Type} [historyFinite : Fintype History]
  (state : RetainedPairedState base capacity scalarWidth empty services Reference History)
  (clear : PairedWindowClearAt base capacity scalarWidth empty params within odd nontrivial
    services Reference state (positionForWindowIndex index))

private def actual_sparse_indexed_paid_view (spec : ModulusSpec capacity) :=
  let measured := @sparse_indexed_retagged_reads base capacity scalarWidth empty params within
    odd nontrivial services environment Reference index History historyFinite state clear spec
  let reader := @sparsePaidRowValue base capacity scalarWidth empty params within odd nontrivial
  let agrees := @sparse_indexed_paid_readers_agree base capacity scalarWidth empty params
    within odd nontrivial index
  recorded_windows_with_named_reader measured reader agrees

private def sparse_indexed_affine_retagged_reads :=
  let spec := @original_field_specification params capacity scalarWidth data
  @actual_sparse_indexed_paid_view base capacity scalarWidth empty params within
    odd nontrivial services environment Reference index History historyFinite state clear spec

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
