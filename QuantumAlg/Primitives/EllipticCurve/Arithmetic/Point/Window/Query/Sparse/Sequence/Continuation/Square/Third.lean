/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Arithmetic
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Column
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Square.Column

/-!
# The paid third query feeds Enable and negative square on its real returned Store

The original input descriptor fixes the actual stored query and all its
paid paths. Both following native children consume that record's real Store.
The independent finite prediction reads the same original table and computes
the third sum followed by the square difference. The factory consumer derives
the existing stored-table domain internally and retains its original inputs.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.EllipticCurve.WindowTables

namespace Query.Sparse.Inputs

/-- The paid query itself writes its independent full sum before any following native stage. -/
lemma input_third_query_result_column (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (within : Nat.le (Arithmetic.Sparse.width params) capacity) (source : Inputs capacity ctx)
    (store : Store ctx)
    (storage : RuntimeTable.CycleStorage (source.parameters 2) store
      (Arithmetic.Sparse.modulus params))
    (environment : (Call.Control.model services).Environment)
    (Reference : Register) (reference : Reference.Index)
    (seedWithin : Nat.le (Arithmetic.Sparse.modulus params).size capacity)
    (input numerator : Fin (Nat.pow 2 capacity)) (flags : Frame.Controls) (address : Address)
    (inputBound : Nat.lt input.val (Arithmetic.Sparse.modulus params))
    (numeratorBound : Nat.lt numerator.val (Arithmetic.Sparse.modulus params))
    (third : source.Outcome (services := services) 2) :
    let table := RuntimeTable.storedWordTable (source.parameters 2) store
    HilbertOperator.applyVec (source.operator params within 2 environment Reference store third)
      (encodedReferenceVector (QubitLayout.canonical _) source.sameWires
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
          input numerator flags address) reference) =
      RuntimeTable.paidScaledVector capacity
        (encodedReferenceVector (QubitLayout.canonical _) source.sameWires
          (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
            (thirdResultWord params within source.stream source.highRemaining source.lowWidth
              source.bounded table seedWithin input numerator flags address)
            numerator flags address) reference) := by
  intro table
  have actual := (input_seeded_query_column params within source 2 (by decide) store environment
    Reference reference third seedWithin input numerator flags address
    inputBound numeratorBound storage) ()
  have target := thirdStages_seeded params within source.stream source.highRemaining
    source.lowWidth source.bounded table seedWithin input numerator flags address
    source.fits storage.canonical inputBound numeratorBound
  exact actual.trans (congrArg (fun raw : Raw capacity =>
    RuntimeTable.paidScaledVector capacity
      (encodedReferenceVector (QubitLayout.canonical _) source.sameWires raw reference)) target)

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)

/-- The fixed descriptor's real returned Store is supplied to both following native operators. -/
def thirdEnableSquareOperator {services : ClassicalOracleModel}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (store : Store ctx) : source.Outcome (services := services) 2 →
      HilbertOperator (ctx.register.prod Reference) :=
  fun third =>
    let returned := (source.record params physical.within 2 store third).1
    (UnitaryOperator.prodTensor
      (physical.nativeOperator (SubtractSquare.program physical) environment returned)
      (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference)) *
    (UnitaryOperator.prodTensor
      (physical.nativeOperator
        (Enable.program capacity physical.stream physical.width physical.widthBound)
        environment returned) (1 : UnitaryOperator Reference) :
          HilbertOperator (ctx.register.prod Reference)) *
    source.operator params physical.within 2 environment Reference store third

/-- The same stored column supplies the actual complete third-to-square numerical action. -/
lemma input_third_enable_square_column {services : ClassicalOracleModel}
    (store : Store ctx)
    (storage : RuntimeTable.CycleStorage (source.parameters 2) store
      (Arithmetic.Sparse.modulus params))
    (environment : (Call.Control.model services).Environment)
    (Reference : Register) (reference : Reference.Index)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params)
    (third : source.Outcome (services := services) 2) :
    HilbertOperator.applyVec
      (thirdEnableSquareOperator physical source environment Reference store third)
      (windowReferenceVector physical
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
          input numerator flags address) reference) =
      RuntimeTable.paidScaledVector capacity
        (windowReferenceVector physical
          (Enable.step capacity physical.stream physical.width physical.widthBound
            (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
              (thirdSquareResultWord physical source store input numerator flags address)
              numerator flags address)) reference) := by
  let table := RuntimeTable.storedWordTable (source.parameters 2) store
  let thirdX := thirdResultWord params physical.within source.stream source.highRemaining
    source.lowWidth source.bounded table physical.inversionWithin input numerator flags address
  let returned := (source.record params physical.within 2 store third).1
  have first := input_third_query_result_column params physical.within source store storage
    environment Reference reference physical.inversionWithin input numerator flags address
    inputBound numeratorBound third
  have next := SubtractSquare.sparse_enable_square_predicted_reference physical environment
    returned thirdX numerator flags address
    (thirdResultWord_lt params physical.within source.stream source.highRemaining source.lowWidth
      source.bounded table physical.inversionWithin input numerator flags address inputBound)
    numeratorBound reference
  have complete := HilbertOperator.applyVec_two first (next.trans (one_smul ℂ _).symm)
  simpa only [thirdEnableSquareOperator, thirdSquareResultWord, RuntimeTable.paidScaledVector,
    mul_one, returned, thirdX, table, Seed.seeded, seededQueryRaw, windowReferenceVector]
    using complete

end Query.Sparse.Inputs

namespace Query.Sparse.Source.WindowProgramData

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)

/-- The actual factory descriptor supplies precisely the original returned-Store operator. -/
def thirdQueryEnableSquareOperator {services : ClassicalOracleModel}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (store : Store ctx) : data.source.Outcome (services := services) 2 →
      HilbertOperator (ctx.register.prod Reference) :=
  Inputs.thirdEnableSquareOperator data.physical data.source environment Reference store

/-- The same independent numerical prediction is read from the original factory table. -/
def thirdQuerySquareResultWord (store : Store ctx) (input numerator : Fin (2 ^ capacity))
    (flags : Frame.Controls) (address : Address) : Fin (2 ^ capacity) :=
  Inputs.thirdSquareResultWord data.physical data.source store input numerator flags address

/-- The original canonical full-word domain is preserved by both actual digit sectors. -/
lemma thirdQuerySquareResultWord_lt (store : Store ctx) (input numerator : Fin (2 ^ capacity))
    (flags : Frame.Controls) (address : Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params) :
    (data.thirdQuerySquareResultWord store input numerator flags address).val <
      Arithmetic.Sparse.modulus params :=
  Inputs.input_thirdSquareResultWord_lt data.physical data.source
    store input numerator flags address inputBound

private def thirdQuerySquareOutputRaw {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (word numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
      (address : Address) : Raw capacity :=
  Enable.step capacity physical.stream physical.width physical.widthBound
    (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
      word numerator flags address)

private def thirdQuerySquareFinalVector {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (word numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (Reference : Register) (reference : Reference.Index)
      : HilbertVector (ctx.register.prod Reference) :=
  let raw : Raw capacity := @thirdQuerySquareOutputRaw params capacity ctx physical
    word numerator flags address
  let vector : HilbertVector (ctx.register.prod Reference) :=
    @windowReferenceVector params capacity ctx physical raw Reference reference
  @RuntimeTable.paidScaledVector (ctx.register.prod Reference) capacity vector

section

attribute [local irreducible] Arithmetic.Sparse.modulus

variable {services : ClassicalOracleModel}
  (store : Store ctx)
  (curve : CurveSpec capacity) (sameModulus : Arithmetic.Sparse.modulus params =
      curve.field.modulus) (point : ClassicalAlgorithms.EllipticCurve.Point curve)
  (values : TableFrame.TableValue curve data.table point store)
  (environment : (Call.Control.model services).Environment)
  (Reference : Register) (reference : Reference.Index)
  (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
  (inputBound : input.val < Arithmetic.Sparse.modulus params)
  (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params)
  (third : @Inputs.Outcome capacity ctx data.source services 2)

private def ThirdQueryEnableSquareAt : Prop :=
  let joint : Register := ctx.register.prod Reference
  let physical := data.physical
  let initialRaw : Raw capacity := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
    physical.inversionWithin input numerator flags address
  let word : Fin (2 ^ capacity) :=
    data.thirdQuerySquareResultWord store input numerator flags address
  let initial : HilbertVector joint :=
    @windowReferenceVector params capacity ctx physical initialRaw Reference reference
  let final : HilbertVector joint :=
    @thirdQuerySquareFinalVector params capacity ctx physical word numerator flags address
      Reference reference
  let operator : HilbertOperator joint :=
    @thirdQueryEnableSquareOperator params capacity highRemaining lowWidth ctx bounded data services
      environment Reference store third
  @thirdColumnEquality joint operator initial final

include sameModulus values inputBound numeratorBound in
/-- Every actual paid third-query branch feeds the literal square at its complete prediction. -/
lemma thirdQuery_enable_square_on_store_column :
    ∀ outcome : @Inputs.Outcome capacity ctx data.source services 2,
      data.ThirdQueryEnableSquareAt store environment Reference reference input numerator flags
        address outcome := by
  intro third
  let physical := data.physical
  let source := data.source
  have storage := @allocated_query_storage params capacity ctx physical.sameWires physical.stream
    highRemaining lowWidth bounded data.fits data.table data.feedback curve sameModulus point
    store values 2
  have actual := @Inputs.input_third_enable_square_column params capacity ctx
    physical source services
    store storage environment Reference reference input numerator flags address
    inputBound numeratorBound third
  exact actual

end

end Query.Sparse.Source.WindowProgramData

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
