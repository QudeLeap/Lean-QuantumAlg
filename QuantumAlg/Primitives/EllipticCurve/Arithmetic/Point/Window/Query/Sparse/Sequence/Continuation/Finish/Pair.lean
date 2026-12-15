/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Finish.Column
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Exceptional
import all QuantumAlg.Core.Base.Gate.Columns

/-!
# The two final paid queries consume their own actual returned stores

The first full finite output supplies the second query. The second table
is read in the actual first returned Store, with its original storage
invariant transported internally. Both measured paths, the full numerical
label and arbitrary Reference remain present.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)

/-- These are the two original full-capacity paid readout amplitudes. -/
def finishPairAmplitude (capacity : Nat) : ℂ :=
  (NormalizedVector.invSqrt2 ^ capacity) * (NormalizedVector.invSqrt2 ^ capacity)

/-- Compute both finite outputs using the same actual chronological classical reads. -/
def finishPairOutput {services : ClassicalOracleModel}
    (store : Store ctx) (fourth : source.Outcome (services := services) (4 : Fin 6))
    (data : Finish.WordInputs params capacity) : Finish.WordInputs params capacity :=
  let middle := finishXInput params physical.within source.stream source.highRemaining
    source.lowWidth source.bounded source.fits
    (RuntimeTable.storedWordTable (source.parameters 4) store) data
  let returned := source.queryReturnedStore params physical.within
    (services := services) 4 store fourth
  finishYInput params physical.within source.stream source.highRemaining
    source.lowWidth source.bounded source.fits
    (RuntimeTable.storedWordTable (source.parameters 5) returned) middle

/-- Every pair of actual query outcomes returns the complete independent finite output. -/
lemma input_finish_pair_output_column {services : ClassicalOracleModel}
    (store : Store ctx) (environment : (Call.Control.model services).Environment)
    (Reference : Register) (reference : Reference.Index)
    (fourth : source.Outcome (services := services) (4 : Fin 6))
    (fifth : source.Outcome (services := services) (5 : Fin 6))
    (data : Finish.WordInputs params capacity)
    (fourthStorage : RuntimeTable.CycleStorage (source.parameters 4) store
      (Arithmetic.Sparse.modulus params))
    (fifthStorage : RuntimeTable.CycleStorage (source.parameters 5) store
      (Arithmetic.Sparse.modulus params)) :
    let returned := source.queryReturnedStore params physical.within
      (services := services) 4 store fourth
    let output := finishPairOutput (services := services) physical source store fourth data
    HilbertOperator.applyVec
      (source.operator params physical.within 5 environment Reference returned fifth *
        source.operator params physical.within 4 environment Reference store fourth)
      (Call.Sparse.Division.vector physical
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
          data.input data.numerator data.flags data.address) (Reference := Reference) reference) =
      finishPairAmplitude capacity • Call.Sparse.Division.vector physical
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity output.seedWithin output.input
          output.numerator output.flags output.address) (Reference := Reference) reference := by
  intro returned output
  let middle := finishXInput params physical.within source.stream source.highRemaining
    source.lowWidth source.bounded source.fits
    (RuntimeTable.storedWordTable (source.parameters 4) store) data
  have first := input_finishX_output_column (services := services) physical source
    store environment Reference reference fourth data fourthStorage
  have retained := sparse_query_returned_cycle_storage (services := services) physical source
    4 5 store fourth fifthStorage
  have second := input_finishY_output_column (services := services) physical source
    returned environment Reference reference fifth middle retained
  exact HilbertOperator.applyVec_two first second

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
