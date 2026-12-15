/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Preparation.FullRange
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Sequence.Observation.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Run

/-! # The actual pure record gains only the mathematical original full-range source -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local instance] Classical.decEq

private def purePairedRecord {ctx : RuntimeCtx .quantum} {scalarWidth : Nat}
    {History : Type} [Fintype History] {Reference : Register} (original : Store ctx × History)
    (basis : ctx.register.Index) (source : NormalizedVector (PairedWindowSource (scalarWidth + 4)))
    (reference : NormalizedVector Reference) :
    State ctx (PairedExecutionReference scalarWidth Reference) History :=
  @ExecutionState.ofValue _ _ _ (Classical.decEq _) original (DensityOperator.ofPure
    (NormalizedVector.prodTensor (NormalizedVector.ket basis)
      (NormalizedVector.prodTensor source reference)))

private def pairedZeroRecord {ctx : RuntimeCtx .quantum} {scalarWidth : Nat}
    {History : Type} [Fintype History] {Reference : Register} (original : Store ctx × History)
    (basis : ctx.register.Index) (reference : NormalizedVector Reference) :
    State ctx (PairedExecutionReference scalarWidth Reference) History :=
  purePairedRecord original basis (NormalizedVector.ket (0, 0)) reference

private lemma source_initial_zero_of_pure {ctx : RuntimeCtx .quantum} {scalarWidth : Nat}
    {History : Type} [Fintype History] {Reference : Register} (original : Store ctx × History)
    (basis : ctx.register.Index) (reference : NormalizedVector Reference) :
    PairedZeroSupport (pairedZeroRecord (scalarWidth := scalarWidth) original basis reference) := by
  intro record entry absent
  unfold pairedZeroRecord purePairedRecord
  by_cases selected : record = original
  · simp only [ExecutionState.ofValue_block, ite_eq_left selected, DensityOperator.ofPure_matrix,
      NormalizedVector.prodTensor_apply, NormalizedVector.ket_apply, ite_eq_right absent,
      zero_mul, mul_zero, star_zero]
  · simp only [ExecutionState.ofValue_block, ite_eq_right selected, DensityOperator.zero_matrix,
      Matrix.zero_apply]

private lemma unitary_ket_of_column {R : Register} (operator : UnitaryOperator R)
    (label : R.Index) (vector : NormalizedVector R)
    (column : ∀ row, operator row label = vector row) :
    operator.apply (NormalizedVector.ket label) = vector := by
  apply NormalizedVector.ext
  intro row
  change operator.applyVec (NormalizedVector.ket label : HilbertVector R) row = vector row
  rw [UnitaryOperator.applyVec, HilbertOperator.applyVec_ket]
  exact column row

private lemma initial_source_column (bits : Nat) (row : (PairedWindowSource bits).Index) :
    chronologicalPreparation bits 0 row (0, 0) = fullRangePairedState bits row := by
  have first := congrArg
    (fun operator : UnitaryOperator (PairedWindowSource bits) => operator row (0, 0))
    (chronological_preparation_initial bits)
  have column := window_sourcePaired_remaining_start_column bits (Nat.zero_add _) row
  have read := UnitaryOperator.prodTensor_apply (uniformPreparation bits)
    (uniformPreparation bits) row (0, 0)
  exact first.trans (column.trans (read.symm.trans
    (window_source_pairedFullRange_zero_column bits row)))

private lemma initial_source_bare_state (bits : Nat) :
    (chronologicalPreparation bits 0).apply (NormalizedVector.ket (0, 0)) =
      fullRangePairedState bits :=
  unitary_ket_of_column (chronologicalPreparation bits 0) (0, 0) (fullRangePairedState bits)
    (initial_source_column bits)

private lemma primary_schedule_consumed_zero (bits : Nat) :
    consumedWindows (schedule bits) = 0 := by
  simp only [consumedWindows, schedule_length, completedWindowCount, Nat.sub_self]

private lemma initial_source_prepares_schedule (scalarWidth : Nat) :
    let bits := scalarWidth + 4
    (chronologicalPreparation bits (consumedWindows (schedule bits))).apply
      (NormalizedVector.ket (0, 0)) = fullRangePairedState bits := by
  intro bits
  have changeCut := congrArg
    (fun cut => (chronologicalPreparation bits cut).apply (NormalizedVector.ket (0, 0)))
    (primary_schedule_consumed_zero bits)
  exact changeCut.trans (initial_source_bare_state bits)

private lemma apply_paired_record_source
    {ctx : RuntimeCtx .quantum} {scalarWidth : Nat} {History : Type} [Fintype History]
    {Reference : Register} (original : Store ctx × History) (basis : ctx.register.Index)
    (source : NormalizedVector (PairedWindowSource (scalarWidth + 4)))
    (reference : NormalizedVector Reference)
    (operator : UnitaryOperator (PairedWindowSource (scalarWidth + 4))) :
    (purePairedRecord original basis source reference).applyUnitary
        (fun _ => referenceAction (UnitaryOperator.prodTensor operator
          (1 : UnitaryOperator Reference))) =
      purePairedRecord original basis (operator.apply source) reference := by
  simp only [purePairedRecord, referenceAction]
  exact window_source_prepare_pure_record (R := ctx.register)
    (S := PairedWindowSource (scalarWidth + 4)) (Reference := Reference)
    original (NormalizedVector.ket basis) source reference operator

private lemma paired_initial_record_prepared
    {ctx : RuntimeCtx .quantum} {scalarWidth : Nat} {History : Type} [Fintype History]
    {Reference : Register} (original : Store ctx × History) (basis : ctx.register.Index)
    (reference : NormalizedVector Reference) :
    let source := pairedZeroRecord (scalarWidth := scalarWidth) original basis reference
    source.applyUnitary (fun _ => referenceAction (chronologicalSourceAction (scalarWidth + 4)
      (consumedWindows (schedule (scalarWidth + 4))) Reference)) =
      @ExecutionState.ofValue _ _ _ (Classical.decEq _) original (DensityOperator.ofPure
        (NormalizedVector.prodTensor (NormalizedVector.ket basis)
          (fullRangeSourceState (scalarWidth + 4) reference))) := by
  intro source
  let bits := scalarWidth + 4
  let operator := chronologicalPreparation bits (consumedWindows (schedule bits))
  let initial := NormalizedVector.ket (R := PairedWindowSource bits) (0, 0)
  have applied := apply_paired_record_source original basis initial reference operator
  have ready := congrArg (fun vector => purePairedRecord original basis vector reference)
    (initial_source_prepares_schedule scalarWidth)
  exact applied.trans ready

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
