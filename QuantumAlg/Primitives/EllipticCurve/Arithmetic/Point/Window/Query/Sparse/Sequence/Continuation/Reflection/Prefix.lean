/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Reflection.CQ
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Reflection.Column
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Exceptional.Value
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Exceptional.Target
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Store
import all QuantumAlg.Core.Base.Gate.Columns

/-!
# The actual exceptional-query record feeds all four original native instructions

The finite query result supplies the next full input record internally.
The following native group reads the real query return Store. Its exact
phase-one column retains the original four native paths in the accepted
CQ law, while the paid query retains every original measured outcome.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

private lemma paid_column_then_native {R : Register}
    {first second : HilbertOperator R} {initial middle final : HilbertVector R} {scalar : ℂ}
    (firstColumn : HilbertOperator.applyVec first initial = scalar • middle)
    (secondColumn : HilbertOperator.applyVec second middle = final) :
    HilbertOperator.applyVec (second * first) initial = scalar • final := by
  rw [HilbertOperator.mul_applyVec, firstColumn, HilbertOperator.applyVec_smul, secondColumn]

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)

/-- The same actual q3 finite output is the complete input of the original native group. -/
def fourthGroupOutput (store : Store ctx) (data : Finish.WordInputs params capacity)
    (storage : RuntimeTable.CycleStorage (source.parameters 3) store
      (Arithmetic.Sparse.modulus params)) : Finish.WordInputs params capacity :=
  reflectionOutputInput physical
    (exceptionalOutputInput params physical.within source.stream source.highRemaining
      source.lowWidth source.bounded source.fits
      (RuntimeTable.storedWordTable (source.parameters 3) store) storage.canonical data)

/-- Each real exceptional query outcome returns its complete canonical finite output record. -/
lemma input_exceptional_output_column {services : ClassicalOracleModel}
    (store : Store ctx) (environment : (Call.Control.model services).Environment)
    (Reference : Register) (reference : Reference.Index)
    (path : source.Outcome (services := services) (3 : Fin 6))
    (data : Finish.WordInputs params capacity)
    (storage : RuntimeTable.CycleStorage (source.parameters 3) store
      (Arithmetic.Sparse.modulus params)) :
    let output := exceptionalOutputInput params physical.within source.stream
      source.highRemaining source.lowWidth source.bounded source.fits
      (RuntimeTable.storedWordTable (source.parameters 3) store) storage.canonical data
    HilbertOperator.applyVec
      (source.operator params physical.within 3 environment Reference store path)
      (Call.Sparse.Division.vector physical
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
          data.input data.numerator data.flags data.address) (Reference := Reference) reference) =
      NormalizedVector.invSqrt2 ^ capacity • Call.Sparse.Division.vector physical
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity output.seedWithin output.input
          output.numerator output.flags output.address) (Reference := Reference) reference := by
  intro output
  have actual := input_seeded_exceptional_target_column params physical.within source 3 rfl
    store environment Reference reference path data.seedWithin data.input data.numerator
    data.flags data.address data.inputBound data.numeratorBound storage
  have label := exceptionalOutputInput_label params physical.within source.stream
    source.highRemaining source.lowWidth source.bounded source.fits
    (RuntimeTable.storedWordTable (source.parameters 3) store) storage.canonical data
  let family := @scaled_sparse_call_vector_label_congr params capacity ctx physical
  let scalarFamily := @family (NormalizedVector.invSqrt2 ^ capacity)
  let referenceFamily := @scalarFamily Reference reference
  have transported := @referenceFamily _ _ label.symm
  exact actual.trans transported

/-- The accepted actual record fixes the native group input to the real q3 return Store. -/
lemma fourth_group_operator_product {services : ClassicalOracleModel} {History : Type}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (path : source.Outcome (services := services) (3 : Fin 6)) :
    fourthGroupOperator (services := services) physical source environment Reference original
        (path, ()) =
      (UnitaryOperator.prodTensor
        (controlledReflectionOperator (services := services) physical environment
          (source.queryReturnedStore params physical.within (services := services)
            3 original.1 path)) (1 : UnitaryOperator Reference) :
        HilbertOperator (ctx.register.prod Reference)) *
      source.operator params physical.within 3 environment Reference original.1 path := rfl

/-- The actual q3 and four-native group return the same independent complete finite output. -/
lemma input_fourth_group_output_column {services : ClassicalOracleModel} {History : Type}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (reference : Reference.Index)
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (path : source.Outcome (services := services) (3 : Fin 6))
    (data : Finish.WordInputs params capacity)
    (storage : RuntimeTable.CycleStorage (source.parameters 3) original.1
      (Arithmetic.Sparse.modulus params)) :
    let output := fourthGroupOutput physical source original.1 data storage
    HilbertOperator.applyVec
      (fourthGroupOperator (services := services) physical source environment Reference original
        (path, ()))
      (Call.Sparse.Division.vector physical
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
          data.input data.numerator data.flags data.address) (Reference := Reference) reference) =
      NormalizedVector.invSqrt2 ^ capacity • Call.Sparse.Division.vector physical
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity output.seedWithin output.input
          output.numerator output.flags output.address) (Reference := Reference) reference := by
  intro output
  let middle := exceptionalOutputInput params physical.within source.stream
    source.highRemaining source.lowWidth source.bounded source.fits
    (RuntimeTable.storedWordTable (source.parameters 3) original.1) storage.canonical data
  have first := input_exceptional_output_column (services := services) physical source original.1
    environment Reference reference path data storage
  have last := controlled_reflection_output_column (services := services) physical environment
    (source.queryReturnedStore params physical.within (services := services) 3 original.1 path)
    middle (Reference := Reference) reference
  have combined := paid_column_then_native first last
  have operator := fourth_group_operator_product (services := services) (History := History)
    physical source environment Reference original path
  exact (congrArg
    (fun matrix : HilbertOperator (ctx.register.prod Reference) =>
      HilbertOperator.applyVec matrix
        (Call.Sparse.Division.vector physical
          (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
            data.input data.numerator data.flags data.address) (Reference := Reference) reference))
    operator).trans combined

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
