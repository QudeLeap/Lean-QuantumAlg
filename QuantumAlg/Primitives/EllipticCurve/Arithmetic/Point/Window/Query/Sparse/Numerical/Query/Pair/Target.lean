/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Gate.Columns
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Pair
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Pair.Vector
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Target

/-! # Actual two-query columns at complete calculated intermediate and final raw states -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section

/-- Both actual paid queries compose through the actual first returned Store and complete seed. -/
lemma input_pair_target_column (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (within : Arithmetic.Sparse.width params ≤ capacity) (source : Query.Sparse.Inputs capacity ctx)
    (store : Store ctx)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) (Reference : Register) (reference : Reference.Index)
    (paths : source.Outcome (services := services) 0 × source.Outcome (services := services) 1)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (input0 numerator0 input1 numerator1 : Fin (2 ^ capacity))
    (flags : Frame.Controls) (address : Address)
    (input0Bound : input0.val < Arithmetic.Sparse.modulus params)
    (numerator0Bound : numerator0.val < Arithmetic.Sparse.modulus params)
    (input1Bound : input1.val < Arithmetic.Sparse.modulus params)
    (numerator1Bound : numerator1.val < Arithmetic.Sparse.modulus params)
    (storage0 : RuntimeTable.CycleStorage (source.parameters 0) store
      (Arithmetic.Sparse.modulus params))
    (storage1 : RuntimeTable.CycleStorage (source.parameters 1)
      (source.record params within 0 store paths.1).1 (Arithmetic.Sparse.modulus params))
    (equal0 : (queryStages params within source.stream source.highRemaining source.lowWidth
      source.bounded source.fits (RuntimeTable.storedWordTable (source.parameters 0) store) 0
      (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
        input0 numerator0 flags address)).2.2 =
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
        input1 numerator1 flags address)
    (target : Raw capacity)
    (equal1 : (queryStages params within source.stream source.highRemaining source.lowWidth
      source.bounded source.fits (RuntimeTable.storedWordTable (source.parameters 1)
        (source.record params within 0 store paths.1).1) 1
      (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
        input1 numerator1 flags address)).2.2 = target) :
    HilbertOperator.applyVec
      (queryPairOperator params within source environment Reference store paths)
      (input_query_vector source Reference reference
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
          input0 numerator0 flags address)) =
      input_pair_scaled_vector source Reference reference target := by
  have firstColumn := input_seeded_target_column params within source 0 (by decide) store
    environment Reference reference paths.1 seedWithin input0 numerator0 flags address
    input0Bound numerator0Bound storage0 _ equal0
  have secondColumn := input_seeded_target_column params within source 1 (by decide)
    (source.record params within 0 store paths.1).1 environment Reference reference paths.2
    seedWithin input1 numerator1 flags address input1Bound numerator1Bound storage1 target equal1
  have paired :=
    HilbertOperator.applyVec_two (R := ctx.register.prod Reference) firstColumn secondColumn
  exact paired

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
