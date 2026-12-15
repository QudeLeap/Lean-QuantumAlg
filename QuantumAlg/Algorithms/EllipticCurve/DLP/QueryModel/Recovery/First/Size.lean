/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.First
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Size

/-! # Static size of the original first recovery round -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP.Canonical.QueryModel.Recovery

noncomputable section

open Execution ClassicalRoutines.EllipticCurve.CandidateCheck.Native

variable {p : Nat} {E : PrimeFieldShortWeierstrass p}

/-- Explicitly include the first round's real initialization and actual round body. -/
lemma full_firstRound_size_le (I : ECDLPInstance E)
    (expansion : FiniteCyclicDLP.OrderExpansion I.subgroupOrder)
    (nontrivial : 2 ≤ (problem I).order) :
    (firstRound I expansion nontrivial).size ≤ firstRoundSizeLimit I := by
  have retained : (retainPersistent (model := Sampling.executionModel I)
      (Sampling.Reuse.context I) (fieldWidth E) (scalarWidth I)).size = 13 := rfl
  have bounded := full_round_size_le I expansion nontrivial
  have allocation : (allocationCode I).size = 1 + (2 * Sampling.sampleWidth I + 5) + 13 := by
    change ((Sampling.Reuse.initialCode I).seq
      (retainPersistent (model := Sampling.executionModel I)
        (Sampling.Reuse.context I) (fieldWidth E) (scalarWidth I))).size = _
    rw [Circuit.circuit_seq_size, Sampling.Reuse.initialCode_size, retained]
  rw [firstRound, Circuit.circuit_seq_size, allocation]
  unfold firstRoundSizeLimit
  omega

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP.Canonical.QueryModel.Recovery
