/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Naturality.Insertion
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Record

/-! # Reference naturality of all six actual sparse stored-array queries

The original Inputs fields supply the selected array, physical native body,
finite outcomes, mask, parity and temporary destinations. Each original query
executes that same literal load/body/unlookup constructor, retaining all original
Store, HiddenState, History and external-reference coherences
[dW19, qcnotes.tex:5381,5405,5409,5420].
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
namespace Point.Window.Query.Sparse.Inputs

noncomputable section

open Execution EncodedBit.WindowLookup

/-- Every original occurrence consumes its actual parameters and complete native body. -/
private lemma code_reference_natural {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (input : Inputs capacity ctx)
    (params : Arithmetic.Sparse.Parameters) (within : Arithmetic.Sparse.width params ≤ capacity)
    (occurrence : Fin 6) {services : ClassicalOracleModel}
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) :
    ReferenceNatural (input.code params within occurrence) environment := by
  exact RuntimeTable.Insertion.circuit_reference_natural
    (input.parameters occurrence) (input.body params within occurrence) environment

end

end Point.Window.Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
