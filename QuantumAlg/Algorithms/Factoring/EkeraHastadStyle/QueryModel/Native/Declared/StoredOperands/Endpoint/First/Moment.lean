/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Repeat

/-! # Original first-batch factor weights composed with the later first-success moment -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution ClassicalRoutines.FirstAccepted.Direct

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- The first sample is retained from an empty selector before the later batches. -/
private lemma firstBatch_moment (N : Nat) (input : Input N) (laterCount : Nat)
    (weight : Factor N → ℂ) :
    (∑ batch, (((Batch.sourceDistribution input) batch).toReal : ℂ) *
      Optional.Distribution.moment (firstSuccessDistribution N input) laterCount
        (Batch.SourceRecovery.packedValue (N := N) batch) weight) =
    ∑ selected : Factor N,
      ((Optional.Distribution.selectedDistribution (firstSuccessDistribution N input)
        (laterCount + 1) selected).toReal : ℂ) * weight selected := by
  let distribution := firstSuccessDistribution N input
  let laterWeight := fun value => Optional.Distribution.moment distribution laterCount value weight
  have pushed := PMF.sum_map_toReal_mul (Batch.sourceDistribution input)
    (Batch.SourceRecovery.packedValue (N := N)) laterWeight
  rw [Batch.SourceRecovery.sourceDistribution_map_packedValue input] at pushed
  have earlier : ∑ factor : Factor N, ((distribution factor).toReal : ℂ) * laterWeight factor =
      Optional.Distribution.moment distribution (laterCount + 1) .optionNone weight :=
    (Optional.Distribution.moment_succ distribution laterCount .optionNone weight).symm
  exact pushed.symm.trans (earlier.trans
    (Optional.Distribution.moment_selected distribution (laterCount + 1) weight))

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
