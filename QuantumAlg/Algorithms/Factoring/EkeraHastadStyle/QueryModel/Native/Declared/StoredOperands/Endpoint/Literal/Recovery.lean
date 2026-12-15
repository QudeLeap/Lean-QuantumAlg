/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Physical
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Recovery.Shared

/-! # Specialize the shared literal recovery to the original declared EH oracle -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution LatticeFixedBatchRecoveryMachine

noncomputable section

/-- The original declared EH endpoint retains its sixteen-member recovery. -/
def literalRecoveryPool (N q m ell wide source : Nat) : ResourcePool (model N) :=
  literalRecoveryPoolFor (model N).quantumOracles q m ell wide source 14

/-- The declared EH ledger and its proved literal event expression have equal multiplicities. -/
lemma runtimeEventEnvelope_eq_literal (N source : Nat) :
    runtimeEventEnvelope (model := model N) N source 14 =
      literalRecoveryPool N (Nat.clog 2 N) (shortLogBits N) (tradeoffBits N)
        (LatticeWideLllMachine.Width N) source :=
  runtimeEventEnvelope_eq_literalFor (model N).quantumOracles N source 14

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
