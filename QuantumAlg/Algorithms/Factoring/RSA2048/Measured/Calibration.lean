/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Configuration
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Success.Count
import all
QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Instances.Native.RSA2048.Parameters
import all
QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Instances.Native.RSA2048.Calibration

/-!
# The original calibrated twenty-member RSA-2048 failure ceiling
-/

namespace QuantumAlg.Factoring.RSA2048.Measured

noncomputable section

open EkeraHastadStyle.Canonical

attribute [local instance] RSA.Configuration.rsa2048

private lemma rsaMeasured2048_model_strongTradeoff {N : Nat} (model : NativeRSA2048.FixedKeyModel
    N) :
    (registerParameters N).m + 1 ≤ 2 * (registerParameters N).ell := by
  change shortLogBits N + 1 ≤ 2 * tradeoffBits N
  exact NativeRSA2048.model_strongTradeoff model.widthModel

/-- The actual twenty-member batch has the exact calibrated conditional failure ceiling. -/
lemma rsaMeasured2048_batchFailure_twenty_le {N : Nat} (model : NativeRSA2048.FixedKeyModel N) :
    sampledBatchOutputPMFAtCount model.val.input RSA.membersPerBatch none ≤
      NativeRSA2048.Calibration.twentyBatchFailure := by
  change sampledBatchOutputPMFAtCount model.val.input 20 none ≤ _
  have bounded := NativeBatchSuccess.sampled_twenty_none_le model.val
    (rsaMeasured2048_model_strongTradeoff model)
  rw [model.property] at bounded
  exact bounded.trans_eq
    NativeRSA2048.Calibration.twentyBatchFailure_eq_one_sub_successFloor.symm

end

end QuantumAlg.Factoring.RSA2048.Measured
