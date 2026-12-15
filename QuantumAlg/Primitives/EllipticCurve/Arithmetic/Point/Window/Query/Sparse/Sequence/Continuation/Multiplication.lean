/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Store

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Product
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Outcome
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Store
import all QuantumAlg.Core.Base.Gate.BasisAction
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Columns.Native
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Density
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Square.Third
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Outcome
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Normal

/-!
# The actual paid third query, square and normal output feed the real multiplication Call

All numerical data come from the same stored original table and input.
Each following child consumes the actual preceding returned Store. The
full paid query path and both native paths remain in the Call's input
history; no collection of supplied child-execution certificates is used.
-/


namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup

/-- The actual complex amplitude of the two paid full-capacity word measurements. -/
def thirdMultiplicationAmplitude (capacity : Nat) : ℂ :=
  NormalizedVector.invSqrt2 ^ capacity * NormalizedVector.invSqrt2 ^ capacity

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)

/-- The query's complete path is retained before the two actual native child records. -/
def thirdSquareOriginal {services : ClassicalOracleModel} {History : Type}
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (third : source.Outcome (services := services) 2) :=
  let queried := Instrument.retainedRecord
    (source.record params physical.within (services := services) 2) original third
  let enabled := Call.Record.stageBeforeLabel
    (physical.native (services := services)
      (Enable.program capacity physical.stream physical.width physical.widthBound))
    (physical.nativeRecord (services := services)
      (Enable.program capacity physical.stream physical.width physical.widthBound)) queried
  Call.Record.stageBeforeLabel
    (physical.native (services := services) (SubtractSquare.program physical))
    (physical.nativeRecord (services := services) (SubtractSquare.program physical)) enabled

/-- This exact operator family uses the actual returned query Store and full native history. -/
def thirdNormalMultiplicationOperator {services : ClassicalOracleModel} {History : Type}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (third : source.Outcome (services := services) 2)
    (path : Call.ResetOutcome (services := services) physical.frame) :
    HilbertOperator (ctx.register.prod Reference) :=
  Call.Sparse.Multiplication.normalCallOperator (services := services)
    physical environment Reference
      (thirdSquareOriginal (services := services) (History := History)
      physical source original third) path *
    thirdEnableSquareOperator physical source environment Reference original.1 third

/-- Both actual native children retain the real third-query returned Store. -/
lemma thirdSquareOriginal_store {services : ClassicalOracleModel} {History : Type}
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (third : source.Outcome (services := services) 2) :
    (thirdSquareOriginal physical source original third).1 =
      (source.record params physical.within (services := services) 2 original.1 third).1 := rfl

/-- The same physical operator uses only the actual returned query Store. -/
def thirdNormalCallAtStore {services : ClassicalOracleModel}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (store : Store ctx) (third : source.Outcome (services := services) 2)
    (path : Call.ResetOutcome (services := services) physical.frame) :
    HilbertOperator (ctx.register.prod Reference) :=
  Call.Sparse.Multiplication.normalCallAtStore physical environment Reference
      (source.record params physical.within (services := services) 2 store third).1 path *
    thirdEnableSquareOperator physical source environment Reference store third

/-- The original full hidden state and History are retained alongside this exact operator. -/
lemma thirdNormalMultiplicationOperator_store
    {services : ClassicalOracleModel} {History : Type}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (third : source.Outcome (services := services) 2)
    (path : Call.ResetOutcome (services := services) physical.frame) :
    thirdNormalMultiplicationOperator physical source environment Reference original third path =
      thirdNormalCallAtStore physical source environment Reference original.1 third path := by
  unfold thirdNormalMultiplicationOperator thirdNormalCallAtStore
  rw [Call.Sparse.Multiplication.sparse_multiplication_normal_at_store,
    thirdSquareOriginal_store]

/-- Actual full records retain every paid query/native/reset path before the final E clear. -/
def thirdCompleteMultiplicationOperator {services : ClassicalOracleModel} {History : Type}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (third : source.Outcome (services := services) 2)
    (path : Call.ResetOutcome (services := services) physical.frame) :
    HilbertOperator (ctx.register.prod Reference) :=
  Call.Sparse.Multiplication.normalClearCallOperator (services := services)
    physical environment Reference
      (thirdSquareOriginal (services := services) (History := History)
        physical source original third) path *
    thirdEnableSquareOperator physical source environment Reference original.1 third

/-- The same complete operator uses the actual third-query returned Store. -/
def thirdCompleteCallAtStore {services : ClassicalOracleModel}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (store : Store ctx) (third : source.Outcome (services := services) 2)
    (path : Call.ResetOutcome (services := services) physical.frame) :
    HilbertOperator (ctx.register.prod Reference) :=
  Call.Sparse.Multiplication.normalClearCallAtStore (services := services)
    physical environment Reference
      (source.queryReturnedStore params physical.within (services := services) 2 store third) path *
    thirdEnableSquareOperator physical source environment Reference store third

/-- Full records and the actual chronological Store interface describe one identical operator. -/
lemma thirdCompleteMultiplicationOperator_store
    {services : ClassicalOracleModel} {History : Type}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (third : source.Outcome (services := services) 2)
    (path : Call.ResetOutcome (services := services) physical.frame) :
    thirdCompleteMultiplicationOperator physical source environment Reference original third path =
      thirdCompleteCallAtStore physical source environment Reference original.1 third path := by
  unfold thirdCompleteMultiplicationOperator thirdCompleteCallAtStore queryReturnedStore
  rw [Call.Sparse.Multiplication.sparse_multiplication_normal_clear_at_store,
    thirdSquareOriginal_store]

-- This genuine original-input computation returns only finite words and a Bool.
-- Its independent numerical data are kept separate from physical encoding elaboration.
attribute [local irreducible] thirdMultiplicationNumbers

attribute [local irreducible] finiteMultiplicationNumbers

/-- The actual paid query and native square output the independent finite model's X field. -/
lemma input_third_numeric_square_column {services : ClassicalOracleModel}
    (store : Store ctx)
    (storage : RuntimeTable.CycleStorage (source.parameters 2) store
      (Arithmetic.Sparse.modulus params))
    (environment : (Call.Control.model services).Environment)
    (Reference : Register) (reference : Reference.Index) (data : CanonicalInput params capacity)
    (third : source.Outcome (services := services) 2) :
    let current := thirdMultiplicationInput physical source store data
    HilbertOperator.applyVec
      (thirdEnableSquareOperator physical source environment Reference store third)
      (windowReferenceVector physical
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
          data.input data.numerator (data.control, (false, data.work)) data.address)
        (Reference := Reference) reference) =
      RuntimeTable.paidScaledVector capacity
        (windowReferenceVector physical
          (Enable.step capacity physical.stream physical.width physical.widthBound
            (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
              current.input current.numerator
              (current.control, (false, current.work)) current.address))
          (Reference := Reference) reference) := by
  intro current
  have actual := input_third_enable_square_column physical source store storage environment
    Reference reference data.input data.numerator (data.control, (false, data.work)) data.address
    data.inputBound data.numeratorBound third
  simpa only [current, thirdMultiplicationInput, thirdMultiplicationNumbers,
    finiteMultiplicationNumbers] using actual

private def multiplicationInputRaw (data : CanonicalInput params capacity) : Raw capacity :=
  let flags : Frame.Controls := (data.control, (false, data.work))
  seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
    data.input data.numerator flags data.address

private def multiplicationOutputRaw (data : CanonicalInput params capacity)
    (numbers : ThirdMultiplicationNumbers capacity) : Raw capacity :=
  let flags : Frame.Controls := (data.control, (numbers.normal, data.work))
  seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
    numbers.x numbers.y flags data.address

private def multiplicationScaledVector (coefficient : ℂ) (raw : Raw capacity)
    (Reference : Register) (reference : Reference.Index) :
    HilbertVector (ctx.register.prod Reference) :=
  let vector : HilbertVector (ctx.register.prod Reference) :=
    @Call.Sparse.Division.vector params capacity ctx physical raw Reference reference
  coefficient • vector

private def finiteMultiplicationStoreFixedColumn {services : ClassicalOracleModel}
    (data : CanonicalInput params capacity)
    (environment : (Call.Control.model services).Environment) (store : Store ctx)
    (seed : Raw capacity) (outcome : Fin (2 ^ capacity))
    (Reference : Register) (reference : Reference.Index) : Prop :=
  let joint : Register := ctx.register.prod Reference
  let numbers := finiteMultiplicationNumbers params (capacity := capacity) physical.within
    physical.inversionWithin physical.stream physical.width physical.widthBound
    data.input data.numerator data.control data.work data.address
  let initial := @multiplicationInputRaw params capacity ctx physical data
  let enabled := Enable.step capacity physical.stream physical.width physical.widthBound initial
  let final := @multiplicationOutputRaw params capacity ctx physical data numbers
  let operator : HilbertOperator joint :=
    Call.Sparse.Multiplication.normalClearCallAtStore (services := services)
      physical environment Reference store
      (Call.Sparse.Multiplication.multiplicationOutcomePath (services := services)
        physical seed outcome)
  let initialVector : HilbertVector joint :=
    @Call.Sparse.Division.vector params capacity ctx physical enabled Reference reference
  let finalVector : HilbertVector joint :=
    @multiplicationScaledVector params capacity ctx physical (NormalizedVector.invSqrt2 ^ capacity)
      final Reference reference
  @Query.Sparse.Source.WindowProgramData.thirdColumnEquality joint operator
    initialVector finalVector

section

variable (prime : (Arithmetic.Sparse.modulus params).Prime)
  (data : CanonicalInput params capacity)
  {services : ClassicalOracleModel} {History : Type}
  (environment : (Call.Control.model services).Environment)
  (store : Store ctx) (recordTail : services.HiddenState × History)
  (seed : Raw capacity) (outcome : Fin (2 ^ capacity))
  (Reference : Register) (reference : Reference.Index)

include prime recordTail in
/-- The complete actual Call consumes only its original finite input record. -/
lemma finite_multiplication_store_column :
    finiteMultiplicationStoreFixedColumn physical data environment store seed outcome
      Reference reference := by
  have actual := Call.Sparse.Multiplication.sparse_multiplication_normal_clear_store_reference
    (services := services) (History := History) (Reference := Reference) physical
    prime data.input data.numerator data.control data.work data.address
    data.inputBound data.numeratorBound environment store recordTail seed outcome reference
  simpa only [finiteMultiplicationStoreFixedColumn, multiplicationInputRaw, multiplicationOutputRaw,
    multiplicationScaledVector, Query.Sparse.Source.WindowProgramData.thirdColumnEquality,
    finiteMultiplicationNumbers, seededQueryRaw]
    using actual

end

private def thirdCompleteMultiplicationFixedColumn {services : ClassicalOracleModel}
    (store : Store ctx) (environment : (Call.Control.model services).Environment)
    (Reference : Register) (reference : Reference.Index)
    (data : CanonicalInput params capacity) (third : source.Outcome (services := services) 2)
    (seed : Raw capacity) (outcome : Fin (2 ^ capacity)) : Prop :=
  let joint : Register := ctx.register.prod Reference
  let numbers := thirdMultiplicationNumbers physical source store data
  let initial := @multiplicationInputRaw params capacity ctx physical data
  let final := @multiplicationOutputRaw params capacity ctx physical data numbers
  let operator : HilbertOperator joint :=
    thirdCompleteCallAtStore (services := services) physical source environment Reference store
      third (Call.Sparse.Multiplication.multiplicationOutcomePath (services := services)
        physical seed outcome)
  let initialVector : HilbertVector joint :=
    @Call.Sparse.Division.vector params capacity ctx physical initial Reference reference
  let finalVector : HilbertVector joint :=
    @multiplicationScaledVector params capacity ctx physical (thirdMultiplicationAmplitude capacity)
      final Reference reference
  @Query.Sparse.Source.WindowProgramData.thirdColumnEquality joint operator
    initialVector finalVector

section

variable {services : ClassicalOracleModel} {History : Type}
  (prime : (Arithmetic.Sparse.modulus params).Prime)
  (store : Store ctx) (recordTail : services.HiddenState × History)
  (storage : RuntimeTable.CycleStorage (source.parameters 2) store
    (Arithmetic.Sparse.modulus params))
  (environment : (Call.Control.model services).Environment)
  (Reference : Register) (reference : Reference.Index)
  (data : CanonicalInput params capacity)
  (third : source.Outcome (services := services) 2)
  (seed : Raw capacity) (outcome : Fin (2 ^ capacity))

include prime recordTail storage in
/-- The real complete third-query child returns independent finite words with E actually cleared. -/
lemma input_third_complete_multiplication_column_actual_path :
    thirdCompleteMultiplicationFixedColumn physical source store environment Reference reference
      data third seed outcome := by
  let current : CanonicalInput params capacity :=
    thirdMultiplicationInput physical source store data
  have first := input_third_numeric_square_column physical source store storage environment
    Reference reference data third
  let returned : Store ctx :=
    source.queryReturnedStore params physical.within (services := services) 2 store third
  have last := finite_multiplication_store_column
    (services := services) (History := History) physical prime current
    environment returned recordTail seed outcome Reference reference
  have complete := HilbertOperator.applyVec_two first last
  have label := thirdMultiplicationInput_final_label physical source store data
  let transportFamily := @scaled_sparse_call_vector_label_congr params capacity ctx physical
  let coefficient : ℂ := thirdMultiplicationAmplitude capacity
  let scalarTransport := @transportFamily coefficient
  let referenceTransport := @scalarTransport Reference reference
  have transported := @referenceTransport _ _ label
  have assembled := Eq.trans complete transported
  exact assembled

end

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
