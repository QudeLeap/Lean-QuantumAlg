/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

meta import QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Second.ProofTerm
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.First.Arithmetic
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Cleared
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Reference

/-!
# The original disabled first prefix retains its complete independent words

The original inactive condition, canonical field bounds and actual paths
are retained. The complete actual first-two-query/full-Call/inverse-enable
column returns its independently computed full word and every original
physical coordinate. No denominator restriction or child action is added.
-/


namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
noncomputable section

private lemma first_inactive_predicted_vector_output
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (Reference : Register) (reference : Reference.Index) :
    Query.Sparse.predictedInactiveClearedNumericalVector physical input numerator flags address
        (Reference := Reference) reference =
      NormalizedVector.rootThreeFactorsAmplitude capacity • Call.Sparse.Division.vector physical
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin input
          (Query.Sparse.Inputs.firstDivisionWord params physical.within physical.inversionWithin
            physical.stream physical.width physical.widthBound input numerator flags address)
          flags address) (Reference := Reference) reference := by
  have label := Query.Sparse.Inputs.first_division_cleared_seeded_label physical
    input numerator flags address
  exact Query.Sparse.Inputs.scaled_sparse_call_vector_label_congr physical
    (NormalizedVector.rootThreeFactorsAmplitude capacity) (Reference := Reference) reference label

/-- The same inactive first-prefix controls, assembled before the dependent query telescope. -/
private def firstInactiveControlFlags (control work : Bool) : Frame.Controls :=
  (control, (false, work))

section OriginalInactiveFirstColumn

variable (params : Arithmetic.Sparse.Parameters)
  {capacity : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (physical : Call.Sparse.Parameters params capacity ctx)
  (highRemaining lowWidth : Nat) (bounded : Nat.le (Nat.add highRemaining lowWidth) 15)
  (sameWidth : physical.width = Nat.add highRemaining lowWidth)
  (fits : Nat.le (Nat.pow 2 lowWidth) capacity)
  (table : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame ctx capacity
    (Nat.pow 2 (Nat.add (Nat.add highRemaining lowWidth) 1)))
  (feedback : Sampling.Storage.Frame ctx capacity capacity (Nat.pow 2 lowWidth))
  (curve : CurveSpec capacity)
  (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
  (point : ClassicalAlgorithms.EllipticCurve.Point curve)
  {History : Type} (original : Store ctx × (services.HiddenState × History))
  (values : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue
    curve table point original.1)
  (input numerator : Fin (Nat.pow 2 capacity)) (control work : Bool) (address : Address)
  (inputBound : Nat.lt input.val (Arithmetic.Sparse.modulus params))
  (numeratorBound : Nat.lt numerator.val (Arithmetic.Sparse.modulus params))
  (environment : (Call.Control.model services).Environment) (Reference : Register)
  (reference : Reference.Index) (seed : Raw capacity) (outcome : Fin (Nat.pow 2 capacity))

include sameWidth sameModulus values inputBound numeratorBound in
/-- The original inactive actual prefix returns the independent full word on every paid path. -/
lemma original_inactive_first_division_output_column :
    let source := Query.Sparse.Sequence.allocatedInputs physical.sameWires physical.stream
      bounded fits table feedback
    ∀ firstPath : source.Outcome (services := services) 0,
    ∀ secondPath : source.Outcome (services := services) 1,
    let initial := Query.Sparse.Seed.seeded physical input numerator
      (control, (false, work)) (address, 0)
    Control.digitEnabled capacity physical.stream (Nat.add highRemaining lowWidth) bounded initial =
      false →
    HilbertOperator.applyVec
      (source.clearedDivisionOperator physical environment Reference original
        (firstPath, secondPath) seed outcome)
      (input_query_vector source Reference reference initial) =
      NormalizedVector.rootThreeFactorsAmplitude capacity • Call.Sparse.Division.vector physical
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin input
          (Query.Sparse.Inputs.firstDivisionWord params physical.within physical.inversionWithin
            physical.stream physical.width physical.widthBound input numerator
            (control, (false, work)) address) (control, (false, work)) address)
        (Reference := Reference) reference := by
  let recordedColumn := @original_inactive_cleared_division_column params capacity ctx services
    physical highRemaining lowWidth bounded sameWidth fits table feedback curve sameModulus point
    History original values input numerator control work address inputBound numeratorBound
    environment Reference reference seed outcome
  let flags := firstInactiveControlFlags control work
  let outputLabel := originalSecondCall[first_inactive_predicted_vector_output][
    params, capacity, ctx, physical, input, numerator, flags, address, Reference, reference]
  intro source firstPath secondPath initial inactive
  have actual := recordedColumn firstPath secondPath inactive
  exact actual.trans outputLabel

end OriginalInactiveFirstColumn

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
