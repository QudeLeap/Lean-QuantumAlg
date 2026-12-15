/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.MeasuredRows
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Entry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Following.Choice
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.ReadbackPaidRows
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Scheduled.Store
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Step.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Following.Read
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Paired.At

/-! # The actual chronological measured Store carries every remaining paid row -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] raw_fed_measured_window_blocks raw_fed_bank_partition_blocks

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
    (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (odd : Arithmetic.Sparse.modulus params % 2 = 1)
    (nontrivial : 1 < Arithmetic.Sparse.modulus params)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register)
  (index : WindowIndex (Nat.add scalarWidth 4))
  {History : Type} [historyFinite : Fintype History]
  (state : RetainedPairedState base capacity scalarWidth empty services Reference History)
  (clear : PairedWindowClearAt base capacity scalarWidth empty params within odd nontrivial
    services Reference state (positionForWindowIndex index))
private def advance_named_sparse_rows
    (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (rest : ScheduledWindowSuffix scalarWidth)
    (original returned : Store (chronologicalRetainedContext base capacity scalarWidth empty))
    (current : SparseIndexedEntryReady base capacity scalarWidth empty params within odd
      nontrivial data index rest original)
    (same : PaidSuffixRowsUnchanged base capacity scalarWidth empty params within odd nontrivial
      original returned) :
    let witness := @OriginalAffineColumnInputs.witness params capacity scalarWidth data
    let offset := @OriginalAffineColumnInputs.offset params capacity scalarWidth data
    PLift (SparsePaidSuffixStore base capacity scalarWidth empty params within odd nontrivial
      witness offset rest returned) :=
  let witness := @OriginalAffineColumnInputs.witness params capacity scalarWidth data
  let offset := @OriginalAffineColumnInputs.offset params capacity scalarWidth data
  let move := same_paid_read_advances_suffix base capacity scalarWidth empty params
    within odd nontrivial witness offset index rest
  move original returned current same

private def indexed_measured_return_retains_named_rows
    (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (rest : ScheduledWindowSuffix scalarWidth) :=
  let spec := original_field_specification data
  let record := @sparse_indexed_measured_row_record base capacity scalarWidth empty params within
    odd nontrivial services environment spec Reference index History historyFinite state clear
  let move := @advance_named_sparse_rows base capacity scalarWidth empty params within odd
    nontrivial index data rest
  advance_with_returned_paid_reads record move

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
