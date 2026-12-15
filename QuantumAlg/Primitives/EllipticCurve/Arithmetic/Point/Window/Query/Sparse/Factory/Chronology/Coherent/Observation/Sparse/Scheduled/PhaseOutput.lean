/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Scheduled.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Retagged.PhaseObservation

/-! # The scheduled consumer returns the phase and paid rows of the same measured record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source
open QuantumAlg.EllipticCurve.FullRange

noncomputable section

attribute [local irreducible] retype_raw_fed_aligned_kernel

private def RowsAndPhase {ctx : RuntimeCtx .quantum} {R : Register}
    (legal : Store ctx → Prop) (phase : Store ctx → ℂ)
    (start finish : R.Index) (arithmetic incoming : ℂ)
    (operator : HilbertOperator R) (returned : Store ctx) : Prop :=
  legal returned ∧ ColumnPhaseLaw operator start finish arithmetic incoming (phase returned)

private def scheduled_output_on_return {ctx : RuntimeCtx .quantum}
    {width : Nat} {R : Register} (references : BitPosition width → CWriteRef ctx (.finite 2))
    (branch : Branch width) (index : WindowIndex width) (rest : List (WindowIndex width))
    (basis : Nat → R.Index) (arithmetic : ℂ) (legal : Store ctx → Prop)
    (entry : Store ctx) (observation : RetaggedPhaseObservations ctx R) : Prop :=
  let before := consumedWindows (index :: rest)
  let after := consumedWindows rest
  let incoming := chronologicalPhaseAtCut references before entry branch
  let phase := fun store => chronologicalPhaseAtCut references after store branch
  @RowsAndPhase ctx R legal phase (basis before) (basis after) arithmetic incoming
    observation.actual observation.returned

private lemma scheduled_produces_on_return {ctx : RuntimeCtx .quantum}
    {width : Nat} {R : Register} (references : BitPosition width → CWriteRef ctx (.finite 2))
    (branch : Branch width) (index : WindowIndex width) (rest : List (WindowIndex width))
    (basis : Nat → R.Index) (arithmetic : ℂ) (legal : Store ctx → Prop)
    (entry : Store ctx) (observation : RetaggedPhaseObservations ctx R)
    (scheduled : ScheduledSuffix (index :: rest)) (rows : legal observation.returned) :
    (phase_consumer_for_observation references branch index rest basis arithmetic legal entry
      observation scheduled rows).produces =
      scheduled_output_on_return references branch index rest basis arithmetic legal entry
        observation :=
  rfl

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
    (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
    (within : Nat.le (Arithmetic.Sparse.width params) capacity)
    (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
    (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)
  (external : Reference.Index)
  (index : WindowIndex (Nat.add scalarWidth 4))
  (rest : ScheduledWindowSuffix scalarWidth)
  {History : Type} [historyFinite : Fintype History]
  (state : RetainedPairedState base capacity scalarWidth empty services Reference History)
  (clear : PairedWindowClearAt base capacity scalarWidth empty params within odd nontrivial
    services Reference state (positionForWindowIndex index))

attribute [local irreducible] chronologicalIndex positionForWindowIndex bankTerminalColumnData

private def sparse_scheduled_kernel_register : Register :=
  let outer := chronologicalRetainedContext base capacity scalarWidth empty
  let ref := PairedExecutionReference scalarWidth Reference
  @Register.prod (@RuntimeCtx.register .quantum outer) ref

private def sparse_scheduled_output_geometry :=
  let witness := @OriginalAffineColumnInputs.witness params capacity scalarWidth data
  let offset := @OriginalAffineColumnInputs.offset params capacity scalarWidth data
  let branch := original_affine_branch data
  let ctx := chronologicalPreparedContext base capacity scalarWidth empty
  let outer := chronologicalRetainedContext base capacity scalarWidth empty
  let total := Nat.add scalarWidth 4
  let references := @retainedWindowResults ctx total
  let label := @sparse_indexed_phase_label base capacity scalarWidth empty params
    Reference data external
  let owned := @SparsePaidSuffixStore base capacity scalarWidth empty params within odd
    nontrivial witness offset rest
  let register := @sparse_scheduled_kernel_register base capacity scalarWidth empty Reference
  let output := @scheduled_output_on_return outer total register
  output references branch index rest label (@Inputs.originalPointWordAmplitude capacity) owned

private def sparse_scheduled_row_output
    (entry : RetainedReadoutEntry (chronologicalPreparedContext base capacity scalarWidth empty)
      (Nat.add scalarWidth 4) services History)
    (mask : PairedMeasuredOutcome base capacity scalarWidth empty params within odd nontrivial
      services index) : Prop :=
  let geometry := @sparse_scheduled_output_geometry base capacity scalarWidth empty params
    within odd nontrivial Reference data external index rest
  let observed := @sparse_retagged_phase_observation_at_mask base capacity scalarWidth empty
    params within odd nontrivial services environment Reference data external index History
    historyFinite state clear entry mask
  geometry entry.1 observed

private lemma sparse_scheduled_phase_returns_rows
    (entry : RetainedReadoutEntry (chronologicalPreparedContext base capacity scalarWidth empty)
      (Nat.add scalarWidth 4) services History)
    (mask : PairedMeasuredOutcome base capacity scalarWidth empty params within odd nontrivial
      services index)
    (current : @SparseIndexedEntryReady base capacity scalarWidth empty params within odd
      nontrivial data index rest entry.1) :
    let consumer := @sparse_actual_scheduled_consumer base capacity scalarWidth empty params within
      odd nontrivial services environment Reference data external index rest History historyFinite
      state clear entry mask current
    let result := @sparse_scheduled_row_output base capacity scalarWidth empty params within
      odd nontrivial services environment Reference data external index rest History historyFinite
      state clear entry mask
    @Eq Prop consumer.produces result := by
  dsimp only [sparse_actual_scheduled_consumer, sparse_indexed_phase_consumer,
    scheduled_consumer_on_readout,
    sparse_indexed_phase_geometry, phase_after_preserved_rows, sparse_scheduled_row_output,
    sparse_scheduled_output_geometry, sparse_scheduled_kernel_register,
    sparse_retagged_phase_observation_at_mask,
    scheduled_observation_on_readout, observe_protected_phase,
    phase_observation_from_protected_reads]
  apply scheduled_produces_on_return

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
