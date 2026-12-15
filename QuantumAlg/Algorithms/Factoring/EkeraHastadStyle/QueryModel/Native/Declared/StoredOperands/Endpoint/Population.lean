/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Specification

/-! # Sound populated factors in the actual borrowed-modulus execution -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) {N : Nat}

/-- Every supported populated output of the complete run is a proper checked factor. -/
lemma borrowedRun_some_sound (input : Input N) (count : Nat) {Reference : Register}
    (original : OracleInput (model N).classicalOracles (borrowedContext base N) Reference)
    (admitted : count ≠ 0 → admitsModulus base N original.localState)
    (word : CShape.Word (modulusBits N))
    (supported : CShape.Value.optionSome word ∈
      ((borrowedRun base noQuantum N count).outputDistribution (sourceEnvironment input)
        original).support) :
    word.toNat ∣ N ∧ 1 < word.toNat ∧ word.toNat < N := by
  rw [borrowedRun_sourceDistribution base noQuantum N input count original
    (fun nonzero => admitsModulus_of_local base N original (admitted nonzero))] at supported
  exact Retry.Finite.AllKeys.sourceDistribution_some_sound input count word supported

/-- The actual completed result has precisely the original populated probability. -/
lemma borrowedRun_populatedProbability (input : Input N) (count : Nat) {Reference : Register}
    (original : OracleInput (model N).classicalOracles (borrowedContext base N) Reference)
    (admitted : count ≠ 0 → admitsModulus base N original.localState) :
    ((borrowedRun base noQuantum N count).outputDistribution (sourceEnvironment input)
      original).toOuterMeasure {output | output ≠ CShape.Value.optionNone} =
        1 - Retry.Finite.AllKeys.sourceFailure input ^ count := by
  rw [borrowedRun_sourceDistribution base noQuantum N input count original
    (fun nonzero => admitsModulus_of_local base N original (admitted nonzero))]
  exact Retry.Finite.AllKeys.sourceDistribution_populated input count

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
