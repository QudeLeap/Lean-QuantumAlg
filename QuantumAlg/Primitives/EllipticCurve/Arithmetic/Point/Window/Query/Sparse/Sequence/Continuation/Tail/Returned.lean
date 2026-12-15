/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.First.Words
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Tail.Column
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Multiplication

/-!
# The actual complete second Call feeds the original full numerical tail

The complete retained record supplies the exceptional query and both later
columns. Its original service state, History, measured outcomes and native
paths remain intact. All later storage conditions are transported internally
through the actual third query and the same complete measured Call.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

/-- These are the original exceptional, final-query and native Unit outcome coordinates. -/
def pointTailOutcome {First Second Third : Type} (first : First) (second : Second)
    (third : Third) : (First × Unit) × (Second × (Third × Unit)) :=
  ((first, ()), (second, (third, ())))

/-- The finite outcome construction retains every original coordinate in the same order. -/
lemma pointTailOutcome_eq {First Second Third : Type} (first : First) (second : Second)
    (third : Third) :
    pointTailOutcome first second third = ((first, ()), (second, (third, ()))) := rfl

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)

/-- This is the genuine complete return after the third query, native pair and second Call. -/
def thirdCompleteReturned {services : ClassicalOracleModel} {History : Type}
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (third : source.Outcome (services := services) 2)
    (path : Call.ResetOutcome (services := services) physical.frame) :=
  Call.Sparse.Multiplication.normalClearCallReturned (services := services) physical
    (thirdSquareOriginal (services := services) physical source original third) path

/-- Every later original source column is valid in that same complete returned record. -/
lemma third_complete_returned_cycle_storage
    {services : ClassicalOracleModel} {History : Type}
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (third : source.Outcome (services := services) 2)
    (path : Call.ResetOutcome (services := services) physical.frame) (next : Fin 6)
    (storage : RuntimeTable.CycleStorage (source.parameters next) original.1
      (Arithmetic.Sparse.modulus params)) :
    RuntimeTable.CycleStorage (source.parameters next)
      (thirdCompleteReturned (services := services) physical source original third path).1
      (Arithmetic.Sparse.modulus params) := by
  have nativeStore := thirdSquareOriginal_store (services := services)
    physical source original third
  have read := congrArg
    (fun store : Store ctx => store.read (source.parameters next).source) nativeStore
  have retained := sparse_query_returned_source_read (services := services)
    physical source 2 next original.1 third
  have beforeStorage := sparse_cycle_storage_of_preserved_source
    (source.parameters next) original.1
    (thirdSquareOriginal (services := services) physical source original third).1
    (Arithmetic.Sparse.modulus params) storage (read.trans retained)
  exact sparse_cleared_returned_cycle_storage (services := services)
    physical source (thirdSquareOriginal (services := services) physical source original third)
    path next beforeStorage

/-- These are the two earlier and three later original full-capacity paid amplitudes. -/
def thirdCompleteTailAmplitude (capacity : Nat) : ℂ :=
  thirdMultiplicationAmplitude capacity * pointTailAmplitude capacity

/-- The independent finite output follows the actual returned Store and its original table. -/
def thirdCompleteTailOutput {services : ClassicalOracleModel} {History : Type}
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (third : source.Outcome (services := services) 2)
    (path : Call.ResetOutcome (services := services) physical.frame)
    (exceptional : source.Outcome (services := services) 3)
    (fourth : source.Outcome (services := services) 4)
    (data : CanonicalInput params capacity)
    (storage : RuntimeTable.CycleStorage (source.parameters 3) original.1
      (Arithmetic.Sparse.modulus params)) : Finish.WordInputs params capacity :=
  pointTailOutput (services := services) physical source
    (thirdCompleteReturned (services := services) physical source original third path).1
    exceptional fourth (thirdMultiplicationOutput physical source original.1 data)
    (third_complete_returned_cycle_storage (services := services)
      physical source original third path 3 storage)

/-- The actual third query and complete second Call feed every original numerical tail outcome. -/
lemma input_third_complete_tail_output_column
    {services : ClassicalOracleModel} {History : Type}
    (prime : (Arithmetic.Sparse.modulus params).Prime)
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (environment : (Call.Control.model services).Environment)
    (Reference : Register) (reference : Reference.Index)
    (data : CanonicalInput params capacity)
    (third : source.Outcome (services := services) 2)
    (seed : Raw capacity) (outcome : Fin (Nat.pow 2 capacity))
    (exceptional : source.Outcome (services := services) 3)
    (fourth : source.Outcome (services := services) 4)
    (fifth : source.Outcome (services := services) 5)
    (storage2 : RuntimeTable.CycleStorage (source.parameters 2) original.1
      (Arithmetic.Sparse.modulus params))
    (storage3 : RuntimeTable.CycleStorage (source.parameters 3) original.1
      (Arithmetic.Sparse.modulus params))
    (storage4 : RuntimeTable.CycleStorage (source.parameters 4) original.1
      (Arithmetic.Sparse.modulus params))
    (storage5 : RuntimeTable.CycleStorage (source.parameters 5) original.1
      (Arithmetic.Sparse.modulus params)) :
    let path := Call.Sparse.Multiplication.multiplicationOutcomePath
      (services := services) physical seed outcome
    let returned := thirdCompleteReturned (services := services)
      physical source original third path
    let output := thirdCompleteTailOutput (services := services)
      physical source original third path exceptional fourth data storage3
    HilbertOperator.applyVec
      (pointTailOperator (services := services) physical source environment Reference returned
          (pointTailOutcome exceptional fourth fifth) *
        thirdCompleteCallAtStore (services := services) physical source environment Reference
          original.1 third path)
      (Call.Sparse.Division.vector physical
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
          data.input data.numerator (firstDivisionControls data.control data.work) data.address)
        (Reference := Reference) reference) =
      thirdCompleteTailAmplitude capacity • Call.Sparse.Division.vector physical
        (Seed.blank output.input output.numerator output.flags (output.address, 0))
        (Reference := Reference) reference := by
  intro path returned output
  have first := input_third_complete_multiplication_column_actual_path
    (services := services) (History := History) physical source prime original.1 original.2
    storage2 environment Reference reference data third seed outcome
  have label := thirdMultiplicationOutput_label physical source original.1 data
  let family := @scaled_sparse_call_vector_label_congr params capacity ctx physical
  let scaled := @family (thirdMultiplicationAmplitude capacity)
  let referenced := @scaled Reference reference
  have transported := @referenced _ _ label.symm
  have firstColumn := first.trans transported
  have actualStorage3 := third_complete_returned_cycle_storage (services := services)
    physical source original third path 3 storage3
  have actualStorage4 := third_complete_returned_cycle_storage (services := services)
    physical source original third path 4 storage4
  have actualStorage5 := third_complete_returned_cycle_storage (services := services)
    physical source original third path 5 storage5
  have last := input_point_tail_output_column (services := services)
    physical source environment Reference reference returned exceptional fourth fifth
    (thirdMultiplicationOutput physical source original.1 data)
    actualStorage3 actualStorage4 actualStorage5
  exact HilbertOperator.applyVec_two firstColumn last

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
