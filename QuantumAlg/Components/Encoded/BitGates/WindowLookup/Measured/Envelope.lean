/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.GateModel.Algorithm.Resources.Events
import all QuantumAlg.Components.Classical.Model.BitWord

/-! # Independent finite labels for a full measured-word reset -/

namespace QuantumAlg.EncodedBit.WindowLookup

noncomputable section

/-- Independent full native allowance for H, actual MZ, paid packing and selected X. -/
def measuredResetWordEnvelope (services : ClassicalOracleModel) (width : Nat) :
    ResourcePool (.quantum AlgorithmGate.model .empty BitWord.model services) :=
  AlgorithmGate.gateEnvelope BitWord.model services width 0 0 +
    (width • ResourcePool.singleton
      (model := .quantum AlgorithmGate.model .empty BitWord.model services)
      (.measurement (2 : ℕ+)) +
      (ResourcePool.singleton
        (model := .quantum AlgorithmGate.model .empty BitWord.model services)
        (.classicalOperation (.nominalEncoding (.packFiniteBits width))) +
        AlgorithmGate.gateEnvelope BitWord.model services width 0 0))

end

end QuantumAlg.EncodedBit.WindowLookup
