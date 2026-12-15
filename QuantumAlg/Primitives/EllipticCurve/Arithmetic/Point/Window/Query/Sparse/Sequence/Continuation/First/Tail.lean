/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.First.Read
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.First.Words
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Tail.Returned

/-!
# The actual first returned record supplies the complete remaining point tail

The same first two query paths, division reset, inverse-enable return,
third query, complete second Call and final paid queries retain their
original Stores, service state and History. Each next table invariant is
transported internally from the original stored table, without a supplied
child execution or table-read certificate.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)

/-- This matrix product reads the actual first and second complete returned records in order. -/
def firstReturnedTailOperator {services : ClassicalOracleModel} {History : Type}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (paths : source.Outcome (services := services) 0 × source.Outcome (services := services) 1)
    (firstSeed : Raw capacity) (firstOutcome : Fin (Nat.pow 2 capacity))
    (third : source.Outcome (services := services) 2)
    (secondSeed : Raw capacity) (secondOutcome : Fin (Nat.pow 2 capacity))
    (exceptional : source.Outcome (services := services) 3)
    (fourth : source.Outcome (services := services) 4)
    (fifth : source.Outcome (services := services) 5) :
    HilbertOperator (ctx.register.prod Reference) :=
  let first := source.clearedDivisionRecord physical original paths firstSeed firstOutcome
  let path := Call.Sparse.Multiplication.multiplicationOutcomePath
    (services := services) physical secondSeed secondOutcome
  let second := thirdCompleteReturned (services := services) physical source first third path
  pointTailOperator (services := services) physical source environment Reference second
      (pointTailOutcome exceptional fourth fifth) *
    thirdCompleteCallAtStore (services := services) physical source environment Reference
      first.1 third path

/-- The finite prediction follows those same actual returned tables and independent word data. -/
def firstReturnedTailOutput {services : ClassicalOracleModel} {History : Type}
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (paths : source.Outcome (services := services) 0 × source.Outcome (services := services) 1)
    (firstSeed : Raw capacity) (firstOutcome : Fin (Nat.pow 2 capacity))
    (third : source.Outcome (services := services) 2)
    (secondSeed : Raw capacity) (secondOutcome : Fin (Nat.pow 2 capacity))
    (exceptional : source.Outcome (services := services) 3)
    (fourth : source.Outcome (services := services) 4)
    (data : CanonicalInput params capacity)
    (storage : RuntimeTable.CycleStorage (source.parameters 3) original.1
      (Arithmetic.Sparse.modulus params)) : Finish.WordInputs params capacity :=
  let first := source.clearedDivisionRecord physical original paths firstSeed firstOutcome
  let path := Call.Sparse.Multiplication.multiplicationOutcomePath
    (services := services) physical secondSeed secondOutcome
  thirdCompleteTailOutput (services := services) physical source first third path
    exceptional fourth data (first_cleared_division_cycle_storage (services := services)
      physical source original paths firstSeed firstOutcome 3 storage)

/-- The real first return feeds the complete second Call and numerical tail on every outcome. -/
lemma input_first_returned_tail_output_column
    {services : ClassicalOracleModel} {History : Type}
    (prime : (Arithmetic.Sparse.modulus params).Prime)
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (paths : source.Outcome (services := services) 0 × source.Outcome (services := services) 1)
    (firstSeed : Raw capacity) (firstOutcome : Fin (Nat.pow 2 capacity))
    (environment : (Call.Control.model services).Environment)
    (Reference : Register) (reference : Reference.Index)
    (data : CanonicalInput params capacity)
    (third : source.Outcome (services := services) 2)
    (secondSeed : Raw capacity) (secondOutcome : Fin (Nat.pow 2 capacity))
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
    let output := firstReturnedTailOutput (services := services) physical source original paths
      firstSeed firstOutcome third secondSeed secondOutcome exceptional fourth data storage3
    HilbertOperator.applyVec
      (firstReturnedTailOperator (services := services) physical source environment Reference
        original paths firstSeed firstOutcome third secondSeed secondOutcome
        exceptional fourth fifth)
      (Call.Sparse.Division.vector physical
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
          data.input data.numerator (firstDivisionControls data.control data.work) data.address)
        (Reference := Reference) reference) =
      thirdCompleteTailAmplitude capacity • Call.Sparse.Division.vector physical
        (Seed.blank output.input output.numerator output.flags (output.address, 0))
        (Reference := Reference) reference := by
  intro output
  have actualStorage2 := first_cleared_division_cycle_storage (services := services)
    physical source original paths firstSeed firstOutcome 2 storage2
  have actualStorage3 := first_cleared_division_cycle_storage (services := services)
    physical source original paths firstSeed firstOutcome 3 storage3
  have actualStorage4 := first_cleared_division_cycle_storage (services := services)
    physical source original paths firstSeed firstOutcome 4 storage4
  have actualStorage5 := first_cleared_division_cycle_storage (services := services)
    physical source original paths firstSeed firstOutcome 5 storage5
  have actual := input_third_complete_tail_output_column
    (services := services)
    (History := History × (source.clearedDivisionCode physical (services := services)).Path)
    physical source prime
    (source.clearedDivisionRecord physical original paths firstSeed firstOutcome)
    environment Reference reference data third secondSeed secondOutcome exceptional fourth fifth
    actualStorage2 actualStorage3 actualStorage4 actualStorage5
  exact actual

/-- The original first and second query outcomes retain their original pair coordinates. -/
def queryPairOutcome {First Second : Type} (first : First) (second : Second) : First × Second :=
  (first, second)

/-- This finite query-pair construction is the unchanged original product coordinate. -/
lemma queryPairOutcome_eq {First Second : Type} (first : First) (second : Second) :
    queryPairOutcome first second = (first, second) := rfl

/-- This is the actual remaining matrix multiplied by the original complete first-prefix matrix. -/
def firstCompletePointWordOperator {services : ClassicalOracleModel} {History : Type}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (paths : source.Outcome (services := services) 0 × source.Outcome (services := services) 1)
    (firstSeed : Raw capacity) (firstOutcome : Fin (Nat.pow 2 capacity))
    (third : source.Outcome (services := services) 2)
    (secondSeed : Raw capacity) (secondOutcome : Fin (Nat.pow 2 capacity))
    (exceptional : source.Outcome (services := services) 3)
    (fourth : source.Outcome (services := services) 4)
    (fifth : source.Outcome (services := services) 5) :
    HilbertOperator (ctx.register.prod Reference) :=
  firstReturnedTailOperator (services := services) physical source environment Reference
      original paths firstSeed firstOutcome third secondSeed secondOutcome
      exceptional fourth fifth *
    source.clearedDivisionOperator physical environment Reference original
      paths firstSeed firstOutcome

/-- The genuine complete matrix calculation exposes exactly its original chronological product. -/
lemma first_complete_point_word_operator_product {services : ClassicalOracleModel} {History : Type}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (paths : source.Outcome (services := services) 0 × source.Outcome (services := services) 1)
    (firstSeed : Raw capacity) (firstOutcome : Fin (Nat.pow 2 capacity))
    (third : source.Outcome (services := services) 2)
    (secondSeed : Raw capacity) (secondOutcome : Fin (Nat.pow 2 capacity))
    (exceptional : source.Outcome (services := services) 3)
    (fourth : source.Outcome (services := services) 4)
    (fifth : source.Outcome (services := services) 5) :
    firstCompletePointWordOperator (services := services) physical source environment Reference
        original paths firstSeed firstOutcome third secondSeed secondOutcome
        exceptional fourth fifth =
  firstReturnedTailOperator (services := services) physical source environment Reference
      original paths firstSeed firstOutcome third secondSeed secondOutcome
      exceptional fourth fifth *
    source.clearedDivisionOperator physical environment Reference original
      paths firstSeed firstOutcome := rfl


end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
