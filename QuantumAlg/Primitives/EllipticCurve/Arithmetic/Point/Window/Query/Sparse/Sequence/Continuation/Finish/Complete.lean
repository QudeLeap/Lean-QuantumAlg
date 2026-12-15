/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Finish.Pair
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Finish.Unseed
import all QuantumAlg.Core.Base.Gate.Columns

/-!
# The actual last two query outcomes precede the original paid reverse seed

The accepted chronological record supplies both query paths and the final
native Unit path. Each query reads its own actual Store. The final dagger
acts on their complete finite output and restores the original blank
auxiliary workspace while preserving the two output words and Reference.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

private lemma scaled_column_then_exact {R : Register}
    {first second : HilbertOperator R} {initial middle final : HilbertVector R} {scalar : ℂ}
    (firstColumn : HilbertOperator.applyVec first initial = scalar • middle)
    (secondColumn : HilbertOperator.applyVec second middle = final) :
    HilbertOperator.applyVec (second * first) initial = scalar • final := by
  rw [HilbertOperator.mul_applyVec, firstColumn, HilbertOperator.applyVec_smul, secondColumn]

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)

/-- This is only matrix association of the accepted actual record's three original children. -/
lemma final_queries_operator_product {services : ClassicalOracleModel} {History : Type}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (fourth : source.Outcome (services := services) (4 : Fin 6))
    (fifth : source.Outcome (services := services) (5 : Fin 6)) :
    finalQueriesOperator (services := services) physical source environment Reference original
        (fourth, (fifth, ())) =
      (UnitaryOperator.prodTensor
        (physical.nativeOperator (services := services) (unseedProgram physical)
          environment original.1) (1 : UnitaryOperator Reference) :
        HilbertOperator (ctx.register.prod Reference)) *
      (source.operator params physical.within 5 environment Reference
          (source.queryReturnedStore params physical.within (services := services)
            4 original.1 fourth) fifth *
        source.operator params physical.within 4 environment Reference original.1 fourth) := by
  change (_ * _) * _ = _ * (_ * _)
  exact mul_assoc _ _ _

/-- Every actual final-query path restores the whole blank workspace with the paid amplitude. -/
lemma input_finish_complete_output_column {services : ClassicalOracleModel} {History : Type}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (reference : Reference.Index)
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (fourth : source.Outcome (services := services) (4 : Fin 6))
    (fifth : source.Outcome (services := services) (5 : Fin 6))
    (data : Finish.WordInputs params capacity)
    (fourthStorage : RuntimeTable.CycleStorage (source.parameters 4) original.1
      (Arithmetic.Sparse.modulus params))
    (fifthStorage : RuntimeTable.CycleStorage (source.parameters 5) original.1
      (Arithmetic.Sparse.modulus params)) :
    let output := finishPairOutput (services := services) physical source original.1 fourth data
    HilbertOperator.applyVec
      (finalQueriesOperator (services := services) physical source environment Reference original
        (fourth, (fifth, ())))
      (Call.Sparse.Division.vector physical
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
          data.input data.numerator data.flags data.address) (Reference := Reference) reference) =
      finishPairAmplitude capacity • Call.Sparse.Division.vector physical
        (Seed.blank output.input output.numerator output.flags (output.address, 0))
        (Reference := Reference) reference := by
  intro output
  have first := input_finish_pair_output_column (services := services) physical source
    original.1 environment Reference reference fourth fifth data fourthStorage fifthStorage
  have last := unseed_output_reference (Reference := Reference) physical environment.quantum
    output reference
  have combined := scaled_column_then_exact first last
  have operator := final_queries_operator_product (services := services) (History := History)
    physical source environment Reference original fourth fifth
  have actual := congrArg
    (fun matrix : HilbertOperator (ctx.register.prod Reference) =>
      HilbertOperator.applyVec matrix
        (Call.Sparse.Division.vector physical
          (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
            data.input data.numerator data.flags data.address) (Reference := Reference) reference))
    operator
  exact actual.trans combined

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
