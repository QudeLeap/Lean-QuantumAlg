/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.First
import all QuantumAlg.Core.Base.Gate.Completion
import all QuantumAlg.Core.Base.State.Density.Completion

/-! # Original-domain completion of the actual full Point columns

Every unselected column retains its original complete native matrix. The
selected prediction is the independent whole Point vector on its original domain.
-/
namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open scoped BigOperators
noncomputable section
namespace Query.Sparse.Inputs

/-- Pointwise sandwich equality preserves every original complete retained fiber. -/
private lemma pointRetainedKrausFiber_congr_sandwich
    {Original Outcome Label : Type} [Fintype Original] [Fintype Outcome] {R : Register}
    (record : Original → Outcome → Label)
    (left right : Original → Outcome → HilbertOperator R)
    (selected : Label) (blocks : Original → HilbertOperator R)
    (same : ∀ original outcome,
      left original outcome * blocks original * (left original outcome).conjTranspose =
        right original outcome * blocks original * (right original outcome).conjTranspose) :
    pointRetainedKrausFiber record left selected blocks =
      pointRetainedKrausFiber record right selected blocks := by
  unfold pointRetainedKrausFiber
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro outcome _
  exact congrArg (fun value : HilbertOperator R =>
    @ite (HilbertOperator R) (record original outcome = selected)
      (Classical.propDecidable _) value 0) (same original outcome)

end Query.Sparse.Inputs

namespace Query.Sparse.Source

private def pointColumnCompletion {R : Register}
    (native : HilbertOperator R) (prediction : R.Index → HilbertVector R)
    (selected : R.Index → Prop) : HilbertOperator R :=
  fun row basis => @ite ℂ (selected basis) (Classical.propDecidable _)
    (prediction basis row) (native row basis)

/-- Complete branch columns before forming the same original retained fiber. -/
private def pointCompletedRetainedFiber
    {Original Outcome Label : Type} [Fintype Original] [Fintype Outcome] {R : Register}
    (densities : Original → DensityOperator R)
    (record : Original → Outcome → Label) (native : Original → Outcome → HilbertOperator R)
    (prediction : Original → R.Index → HilbertVector R)
    (selected : Original → R.Index → Prop) : Label → HilbertOperator R :=
  fun result => Inputs.pointRetainedKrausFiber record
    (fun original outcome => pointColumnCompletion (native original outcome)
      (prediction original) (selected original)) result
      (fun original => (densities original).matrix)

/-- Complete the original retained fiber using its actual supported columns. -/
private lemma pointRetainedKrausFiber_completion
    {Original Outcome Label : Type} [Fintype Original] [Fintype Outcome] {R : Register}
    (densities : Original → DensityOperator R)
    (record : Original → Outcome → Label) (native : Original → Outcome → HilbertOperator R)
    (prediction : Original → R.Index → HilbertVector R)
    (selected domain : Original → R.Index → Prop)
    (supported : ∀ original basis, selected original basis → ¬domain original basis →
      (densities original).matrix basis basis = 0)
    (vectors : ∀ original outcome basis, domain original basis →
      HilbertOperator.applyVec (native original outcome) (NormalizedVector.ket basis) =
        prediction original basis) :
    (fun result => Inputs.pointRetainedKrausFiber record native result
      (fun original => (densities original).matrix)) =
      pointCompletedRetainedFiber densities record native prediction selected := by
  funext result
  apply Inputs.pointRetainedKrausFiber_congr_sandwich
  intro original outcome
  apply DensityOperator.conjugation_completion_on_domain (densities original)
    (native original outcome)
    (pointColumnCompletion (native original outcome) (prediction original) (selected original))
    (selected original) (domain original)
  · exact supported original
  · intro basis allowed row
    exact HilbertOperator.column_completion_of_vector (native original outcome)
      (prediction original basis) basis row (selected original basis) (domain original basis)
      allowed (vectors original outcome basis)

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
