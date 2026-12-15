/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Word
import all QuantumAlg.Core.Execution.Input.Oracle
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Empty

/-! # Evaluate the empty run at its retained optional result -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit Sampling.Recovery

noncomputable section

attribute [local irreducible] AlgorithmRun.outputDistribution

private lemma probability_one_of_pure {Value : Type*}
    (value : Value) (distribution : PMF Value) (pure : distribution = PMF.pure value) :
    distribution value = 1 :=
  (congrArg (fun observed : PMF Value => observed value) pure).trans (PMF.pure_apply_self value)

private lemma original_empty_retry_none
    (services : ClassicalOracleModel) (base : RuntimeCtx .quantum) (scalarWidth : Nat)
    {Reference : Register} (environment : (StoredWordInput.model services).Environment)
    (input : OracleInput services base Reference) :
    (emptyRetryRun services base scalarWidth).outputDistribution environment input
      (CShape.Value.optionNone (payload := .unsignedWord (scalarWidth + 4))) = 1 :=
  probability_one_of_pure
    (CShape.Value.optionNone (payload := .unsignedWord (scalarWidth + 4)))
    ((emptyRetryRun services base scalarWidth).outputDistribution environment input)
    (emptyRetryRun_distribution services base scalarWidth environment input)

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
