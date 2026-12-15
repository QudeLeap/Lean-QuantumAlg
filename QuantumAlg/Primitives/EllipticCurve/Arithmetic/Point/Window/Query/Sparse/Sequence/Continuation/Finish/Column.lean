/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Finish.Value
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Finish.Target
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Reference

/-!
# Every actual final-query outcome returns the independent original finite output

Each query reads the actual Store at its own position. The original paid
coefficient, complete numerical label and arbitrary Reference remain in
the column. The finite next input is constructed by its data producer;
no quantum execution or equality certificate is supplied by a caller.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)

/-- The actual q4 path returns the whole finite X-update record with its original scalar. -/
lemma input_finishX_output_column {services : ClassicalOracleModel}
    (store : Store ctx) (environment : (Call.Control.model services).Environment)
    (Reference : Register) (reference : Reference.Index)
    (path : source.Outcome (services := services) (4 : Fin 6))
    (data : Finish.WordInputs params capacity)
    (storage : RuntimeTable.CycleStorage (source.parameters 4) store
      (Arithmetic.Sparse.modulus params)) :
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
      data.input data.numerator data.flags data.address
    let output := finishXInput params physical.within source.stream source.highRemaining
      source.lowWidth source.bounded source.fits
      (RuntimeTable.storedWordTable (source.parameters 4) store) data
    HilbertOperator.applyVec
      (source.operator params physical.within 4 environment Reference store path)
      (Call.Sparse.Division.vector physical initial (Reference := Reference) reference) =
      NormalizedVector.invSqrt2 ^ capacity • Call.Sparse.Division.vector physical
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity output.seedWithin output.input
          output.numerator output.flags output.address) (Reference := Reference) reference := by
  intro initial output
  have actual := Finish.input_query4_column params physical.within source store environment
    Reference reference path data storage
  have label := finishXInput_label params physical.within source.stream source.highRemaining
    source.lowWidth source.bounded source.fits
    (RuntimeTable.storedWordTable (source.parameters 4) store) data
  let family := @scaled_sparse_call_vector_label_congr params capacity ctx physical
  let scalarFamily := @family (NormalizedVector.invSqrt2 ^ capacity)
  let referenceFamily := @scalarFamily Reference reference
  have transported := @referenceFamily _ _ label
  exact actual.trans transported

/-- The actual q5 path returns the whole finite Y-update record with its original scalar. -/
lemma input_finishY_output_column {services : ClassicalOracleModel}
    (store : Store ctx) (environment : (Call.Control.model services).Environment)
    (Reference : Register) (reference : Reference.Index)
    (path : source.Outcome (services := services) (5 : Fin 6))
    (data : Finish.WordInputs params capacity)
    (storage : RuntimeTable.CycleStorage (source.parameters 5) store
      (Arithmetic.Sparse.modulus params)) :
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
      data.input data.numerator data.flags data.address
    let output := finishYInput params physical.within source.stream source.highRemaining
      source.lowWidth source.bounded source.fits
      (RuntimeTable.storedWordTable (source.parameters 5) store) data
    HilbertOperator.applyVec
      (source.operator params physical.within 5 environment Reference store path)
      (Call.Sparse.Division.vector physical initial (Reference := Reference) reference) =
      NormalizedVector.invSqrt2 ^ capacity • Call.Sparse.Division.vector physical
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity output.seedWithin output.input
          output.numerator output.flags output.address) (Reference := Reference) reference := by
  intro initial output
  have actual := Finish.input_query5_column params physical.within source store environment
    Reference reference path data storage
  have label := finishYInput_label params physical.within source.stream source.highRemaining
    source.lowWidth source.bounded source.fits
    (RuntimeTable.storedWordTable (source.parameters 5) store) data
  let family := @scaled_sparse_call_vector_label_congr params capacity ctx physical
  let scalarFamily := @family (NormalizedVector.invSqrt2 ^ capacity)
  let referenceFamily := @scalarFamily Reference reference
  have transported := @referenceFamily _ _ label
  exact actual.trans transported

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
