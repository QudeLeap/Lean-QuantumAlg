/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Column
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Tail
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Reflection.Prefix
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Finish.Complete
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Exceptional
import all QuantumAlg.Core.Base.Gate.Columns

/-!
# The complete actual exceptional-query to reverse-seed numerical tail

The original occurrence-3 query and its native group feed the real final
two-query/reverse-seed record. Original later-column storage invariants
are transported internally along the actual query and native records.
Every measured outcome, native path, Hidden coordinate, History and
Reference remains in the accepted tail operator and its numerical column.
-/


namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

private lemma actual_two_operator_columns {R : Register}
    {whole first second : HilbertOperator R}
    {initial middle final : HilbertVector R} {a b : ℂ}
    (same : whole = second * first)
    (firstColumn : HilbertOperator.applyVec first initial = a • middle)
    (secondColumn : HilbertOperator.applyVec second middle = b • final) :
    HilbertOperator.applyVec whole initial = (a * b) • final :=
  (congrArg (fun matrix : HilbertOperator R => HilbertOperator.applyVec matrix initial)
    same).trans (HilbertOperator.applyVec_two firstColumn secondColumn)

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)

/-- These are exactly the three original paid full-capacity query amplitudes. -/
def pointTailAmplitude (capacity : Nat) : ℂ :=
  NormalizedVector.invSqrt2 ^ capacity * finishPairAmplitude capacity

/-- The finite output uses the actual query and native returned stores in their original order. -/
def pointTailOutput {services : ClassicalOracleModel}
    (store : Store ctx) (third : source.Outcome (services := services) (3 : Fin 6))
    (fourth : source.Outcome (services := services) (4 : Fin 6))
    (data : Finish.WordInputs params capacity)
    (storage : RuntimeTable.CycleStorage (source.parameters 3) store
      (Arithmetic.Sparse.modulus params)) : Finish.WordInputs params capacity :=
  let returned := (controlledReflectionRecord (services := services) physical
    (source.queryReturnedStore params physical.within (services := services) 3 store third)).1
  finishPairOutput (services := services) physical source returned fourth
    (fourthGroupOutput physical source store data storage)

/-- The genuine full record has exactly the store computed by the two actual store records. -/
lemma fourth_group_record_store {services : ClassicalOracleModel} {History : Type}
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (third : source.Outcome (services := services) (3 : Fin 6)) :
    (fourthGroupRecord (services := services) physical source original (third, ())).1 =
      (controlledReflectionRecord (services := services) physical
        (source.queryReturnedStore params physical.within (services := services)
          3 original.1 third)).1 := rfl

/-- The real earlier query/native return retains the original later-column storage domain. -/
lemma fourth_group_returned_cycle_storage
    {services : ClassicalOracleModel} {History : Type}
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (third : source.Outcome (services := services) (3 : Fin 6)) (next : Fin 6)
    (storage : RuntimeTable.CycleStorage (source.parameters next) original.1
      (Arithmetic.Sparse.modulus params)) :
    RuntimeTable.CycleStorage (source.parameters next)
      (fourthGroupRecord (services := services) physical source original (third, ())).1
      (Arithmetic.Sparse.modulus params) := by
  have grouped := fourth_group_record_store (services := services) (History := History)
    physical source original third
  have native := controlledReflectionRecord_store (services := services) physical
    (source.queryReturnedStore params physical.within (services := services) 3 original.1 third)
  have read := congrArg
    (fun store : Store ctx => store.read (source.parameters next).source) (grouped.trans native)
  have retained := sparse_query_returned_source_read (services := services) physical source
    3 next original.1 third
  exact sparse_cycle_storage_of_preserved_source (source.parameters next) original.1
    (fourthGroupRecord (services := services) physical source original (third, ())).1
    (Arithmetic.Sparse.modulus params) storage (read.trans retained)

/-- This exposes only the true chronological matrix product of the two original tail children. -/
lemma point_tail_operator_product {services : ClassicalOracleModel} {History : Type}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (third : source.Outcome (services := services) (3 : Fin 6))
    (fourth : source.Outcome (services := services) (4 : Fin 6))
    (fifth : source.Outcome (services := services) (5 : Fin 6)) :
    pointTailOperator (services := services) physical source environment Reference original
        ((third, ()), (fourth, (fifth, ()))) =
      finalQueriesOperator (services := services) physical source environment Reference
          (fourthGroupRecord (services := services) physical source original (third, ()))
          (fourth, (fifth, ())) *
        fourthGroupOperator (services := services) physical source environment Reference original
          (third, ()) := rfl

private def pointTailInputVector (data : Finish.WordInputs params capacity)
    (Reference : Register) (reference : Reference.Index) :
    HilbertVector (ctx.register.prod Reference) :=
  let initial : Raw capacity := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
    data.seedWithin data.input data.numerator data.flags data.address
  @Call.Sparse.Division.vector params capacity ctx physical initial Reference reference

private def pointTailBlankVector (output : Finish.WordInputs params capacity)
    (Reference : Register) (reference : Reference.Index) :
    HilbertVector (ctx.register.prod Reference) :=
  let suffix : Address × Extra capacity := (output.address, 0)
  let blank : Raw capacity := Seed.blank output.input output.numerator output.flags suffix
  let vector : HilbertVector (ctx.register.prod Reference) :=
    @Call.Sparse.Division.vector params capacity ctx physical blank Reference reference
  pointTailAmplitude capacity • vector

section

variable {services : ClassicalOracleModel} {History : Type}
  (environment : (Call.Control.model services).Environment)
  (Reference : Register) (reference : Reference.Index)
  (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
  (third : source.Outcome (services := services) (3 : Fin 6))
  (fourth : source.Outcome (services := services) (4 : Fin 6))
  (fifth : source.Outcome (services := services) (5 : Fin 6))
  (data : Finish.WordInputs params capacity)
  (storage3 : RuntimeTable.CycleStorage (source.parameters 3) original.1
    (Arithmetic.Sparse.modulus params))
  (storage4 : RuntimeTable.CycleStorage (source.parameters 4) original.1
    (Arithmetic.Sparse.modulus params))
  (storage5 : RuntimeTable.CycleStorage (source.parameters 5) original.1
    (Arithmetic.Sparse.modulus params))

private def PointTailOutputColumnAt : Prop :=
  let joint : Register := ctx.register.prod Reference
  let output := pointTailOutput (services := services) physical source original.1
    third fourth data storage3
  let operator : HilbertOperator joint :=
    pointTailOperator (services := services) physical source environment Reference original
      ((third, ()), (fourth, (fifth, ())))
  let initial : HilbertVector joint :=
    @pointTailInputVector params capacity ctx physical data Reference reference
  let final : HilbertVector joint :=
    @pointTailBlankVector params capacity ctx physical output Reference reference
  @Query.Sparse.Source.WindowProgramData.thirdColumnEquality joint operator initial final

include storage4 storage5 in
/-- The actual whole tail gives its independent full blank output at every original outcome. -/
lemma input_point_tail_output_column :
    PointTailOutputColumnAt physical source environment Reference reference
      original third fourth fifth
      data storage3 := by
  have first := input_fourth_group_output_column (services := services) (History := History)
    physical source environment Reference reference original third data storage3
  have actualStorage4 := fourth_group_returned_cycle_storage (services := services)
    (History := History) physical source original third 4 storage4
  have actualStorage5 := fourth_group_returned_cycle_storage (services := services)
    (History := History) physical source original third 5 storage5
  have last := input_finish_complete_output_column (services := services)
    physical source environment Reference reference
    (fourthGroupRecord (services := services) physical source original (third, ()))
    fourth fifth (fourthGroupOutput physical source original.1 data storage3)
    actualStorage4 actualStorage5
  have operator := point_tail_operator_product (services := services) (History := History)
    physical source environment Reference original third fourth fifth
  have actual := actual_two_operator_columns (R := ctx.register.prod Reference) operator first last
  exact actual

end

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
