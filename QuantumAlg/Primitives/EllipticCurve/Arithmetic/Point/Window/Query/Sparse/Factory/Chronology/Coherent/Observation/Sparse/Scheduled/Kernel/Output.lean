/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Scheduled.PhaseOutput
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Scheduled.Kernel.Fields
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Step

/-! # Retag the actual paid phase and row proof to the chronological observed window -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source
open QuantumAlg.EllipticCurve.FullRange

noncomputable section

attribute [local irreducible] retype_raw_fed_aligned_kernel

private def observed_kernel_output {Ctx : RuntimeCtx .quantum} {R : Register}
    (operator : HilbertOperator R) (returned : Store Ctx) : RetaggedPhaseObservations Ctx R :=
  @RetaggedPhaseObservations.mk Ctx R operator operator returned returned rfl rfl

private def output_from_kernel_record {Ctx : RuntimeCtx .quantum} {R : Register}
    {Entry Mask Returned : Type}
    (geometry : Store Ctx → RetaggedPhaseObservations Ctx R → Prop)
    (entryStore : Entry → Store Ctx) (returnedStore : Returned → Store Ctx)
    (operators : Entry → Mask → HilbertOperator R)
    (records : Entry → Mask → Returned) : Entry → Mask → Prop :=
  fun entry mask =>
    geometry (entryStore entry) (observed_kernel_output (operators entry mask)
      (returnedStore (records entry mask)))

private def output_from_aligned_kernel {ctx : RuntimeCtx .quantum} {R : Register}
    {Before After Mask : Type} [Fintype (Store ctx × Before)]
    [Fintype (Store ctx × After)] [Fintype Mask]
    {state : ExecutionState (Store ctx × Before) R}
    {finish : ExecutionState (Store ctx × After) R}
    (geometry : Store ctx → RetaggedPhaseObservations ctx R → Prop)
    (measured : AlignedMeasuredColumn (Outcome := Mask) state finish) :=
  let kernel := measured.kernel
  output_from_kernel_record geometry Prod.fst Prod.fst kernel.operator kernel.record

private lemma scheduled_output_retag {ctx : RuntimeCtx .quantum}
    {width : Nat} {R : Register} (references : BitPosition width → CWriteRef ctx (.finite 2))
    (branch : Branch width) (index : WindowIndex width) (rest : List (WindowIndex width))
    (basis : Nat → R.Index) (arithmetic : ℂ) (legal : Store ctx → Prop)
    (entry : Store ctx) (observation : RetaggedPhaseObservations ctx R)
    {operator : HilbertOperator R} {returned : Store ctx}
    (sameOperator : observation.actual = operator) (sameStore : observation.returned = returned) :
    scheduled_output_on_return references branch index rest basis arithmetic legal entry
      observation =
      scheduled_output_on_return references branch index rest basis arithmetic legal entry
        (observed_kernel_output operator returned) :=
  let before := consumedWindows (index :: rest)
  let after := consumedWindows rest
  let phase := fun store => chronologicalPhaseAtCut references after store branch
  let incoming := chronologicalPhaseAtCut references before entry branch
  congrArg₂ (@RowsAndPhase ctx R legal phase (basis before) (basis after) arithmetic incoming)
    sameOperator sameStore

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

private def SparseScheduledKernelOutput :
    RetainedReadoutEntry (chronologicalPreparedContext base capacity scalarWidth empty)
      (Nat.add scalarWidth 4) services History →
    PairedMeasuredOutcome base capacity scalarWidth empty params within odd nontrivial
      services index → Prop :=
  let geometry := @sparse_scheduled_output_geometry base capacity scalarWidth empty params
    within odd nontrivial Reference data external index rest
  let actual := @sparse_phase_scheduled_window base capacity scalarWidth empty params within
    odd nontrivial services environment Reference data index History historyFinite state clear
  let output := @output_from_aligned_kernel _ _ _ _ _ _ _ _ _ _ geometry
  output actual

-- The aligned kernel compares the same scheduled operator and returned retained store.
private lemma sparse_scheduled_output_is_kernel
    (entry : RetainedReadoutEntry (chronologicalPreparedContext base capacity scalarWidth empty)
      (Nat.add scalarWidth 4) services History)
    (mask : PairedMeasuredOutcome base capacity scalarWidth empty params within odd nontrivial
      services index) :
    let observed := @sparse_scheduled_row_output base capacity scalarWidth empty params within
      odd nontrivial services environment Reference data external index rest History historyFinite
      state clear entry mask
    let actual := @SparseScheduledKernelOutput base capacity scalarWidth empty params within
      odd nontrivial services environment Reference data external index rest History historyFinite
      state clear entry mask
    @Eq Prop observed actual := by
  dsimp only [sparse_scheduled_row_output, sparse_scheduled_output_geometry,
    SparseScheduledKernelOutput, output_from_aligned_kernel, output_from_kernel_record]
  have fields := @sparse_scheduled_fields_agree base capacity scalarWidth empty params within
    odd nontrivial services environment Reference data external index History historyFinite
    state clear entry mask
  apply scheduled_output_retag
  · exact fields.1
  · exact fields.2

-- The actual admitted step supplies the aligned kernel output at this measured mask.
private lemma sparse_scheduled_output_at_kernel
    (entry : RetainedReadoutEntry (chronologicalPreparedContext base capacity scalarWidth empty)
      (Nat.add scalarWidth 4) services History)
    (mask : PairedMeasuredOutcome base capacity scalarWidth empty params within odd nontrivial
      services index)
    (current : @SparseIndexedEntryReady base capacity scalarWidth empty params within odd
      nontrivial data index rest entry.1) :
    @SparseScheduledKernelOutput base capacity scalarWidth empty params within
      odd nontrivial services environment Reference data external index rest History historyFinite
      state clear entry mask :=
  let proof := @actual_sparse_step_at base capacity scalarWidth empty params within odd
    nontrivial services environment Reference data external index rest History historyFinite
    state clear entry mask current
  let output := @sparse_scheduled_phase_returns_rows base capacity scalarWidth empty params
    within odd nontrivial services environment Reference data external index rest History
    historyFinite state clear entry mask current
  let kernel := @sparse_scheduled_output_is_kernel base capacity scalarWidth empty params
    within odd nontrivial services environment Reference data external index rest History
    historyFinite state clear entry mask
  let exactOutput := @Eq.trans Prop _ _ _ output kernel
  Eq.mp exactOutput proof.down

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
