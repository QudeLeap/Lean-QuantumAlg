/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.AlignedRows
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.NamedRows
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Scheduled.Store
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Step.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Following.Read
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Paired.At

/-! # The actual window preserves its retained row reads and phase record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window
  QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] retype_raw_fed_aligned_kernel raw_fed_measured_window_blocks
  raw_fed_bank_partition_blocks divisionInputShape

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)

variable
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (spec : ModulusSpec capacity) (Reference : Register)
  (index : WindowIndex (Nat.add scalarWidth 4))
variable {History : Type} [historyFinite : Fintype History]
variable (state : RetainedPairedState base capacity scalarWidth empty services Reference History)
variable (clear : PairedWindowClearAt base capacity scalarWidth empty params within odd nontrivial
  services Reference state (positionForWindowIndex index))

private def sparse_indexed_retag_observations :=
  let total := Nat.add scalarWidth 4
  let position := @positionForWindowIndex (Nat.add scalarWidth 4) index
  let numerical : Sampling.WindowIndex total := @Sampling.chronologicalIndex total position
  let bank := chronologicalBankProgramData base capacity scalarWidth empty params
    within odd nontrivial numerical
  let fit := chronological_window_within numerical capacity
  let coordinates := @chronologicalCutCoordinates total capacity position
  let ctx := chronologicalPreparedContext base capacity scalarWidth empty
  let last := pairedWindowCode base capacity scalarWidth empty params within odd nontrivial
    services index
  let same := paired_window_code_at base capacity scalarWidth empty params within odd
    nontrivial services index
  @retained_indexed_observation_at params capacity _ _ _ total _ _ _ ctx
    bank fit (PairedWindowSource total) coordinates services environment spec
    Reference History historyFinite state clear last same

private def sparse_indexed_aligned_row_record :=
  let total := Nat.add scalarWidth 4
  let position := @positionForWindowIndex (Nat.add scalarWidth 4) index
  let numerical : Sampling.WindowIndex total := @Sampling.chronologicalIndex total position
  let bank := chronologicalBankProgramData base capacity scalarWidth empty params
    within odd nontrivial numerical
  let fit := chronological_window_within numerical capacity
  let coordinates := @chronologicalCutCoordinates total capacity position
  let ctx := chronologicalPreparedContext base capacity scalarWidth empty
  let last := pairedWindowCode base capacity scalarWidth empty params within odd nontrivial
    services index
  let same := paired_window_code_at base capacity scalarWidth empty params within odd
    nontrivial services index
  let choose := @retained_row_choice base capacity scalarWidth empty params within
    odd nontrivial position
  @aligned_rows_of_retained_bank params capacity _ _ _ total _ _ _ ctx
    bank fit (PairedWindowSource total) coordinates services environment spec
    Reference History historyFinite state clear last same (ChronologicalPosition scalarWidth)
    choose

private def indexed_aligned_return_retains_rows
    (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (rest : ScheduledWindowSuffix scalarWidth) :=
  let spec := original_field_specification data
  let record := @sparse_indexed_aligned_row_record base capacity scalarWidth empty params within
    odd nontrivial services environment spec Reference index History historyFinite state clear
  let move := @advance_named_sparse_rows base capacity scalarWidth empty params within odd
    nontrivial index data rest
  advance_with_returned_paid_reads record move

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
