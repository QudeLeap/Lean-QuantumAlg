/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Model.BitWord.Selection
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Model
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Circuit.Depth
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Circuit.Resources
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Reload
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.ResultWidth
import all QuantumAlg.Primitives.ZReset.Bank

/-! # Independent event and time allowances of the complete measured round -/

namespace QuantumAlg.ShortDLP.CompiledMAU.RuntimeRound

noncomputable section

/-- Independent measurement, conversion, reset and literal seed-X budget. -/
def eventEnvelope (m ell width N : Nat) : ResourcePool model :=
  compiledCircuitEventEnvelopeInClassicalContext m ell width N BitWord.model .empty +
    (resultBits m ell width • ResourcePool.singleton (model := model) (.measurement (2 : ℕ+)) +
      (ResourcePool.singleton (model := model)
          (.classicalOperation (BitWord.selectedCoordinate (execution := model)
            (.nominalEncoding (.packFiniteBits (resultBits m ell width))))) +
        (ZReset.Bank.envelope (oracles := .empty)
            (totalQubits (registerParameters m ell width)) BitWord.model +
          reloadXCount m ell width N •
            ResourcePool.singleton (model := model) (.gate .singleQubit))))

/-- Independent serial-stage bound including every operation between consecutive rounds. -/
def unitDepthBound (m ell width N : Nat) : Nat :=
  compiledCircuitEventUnitDepth m ell width N +
    (resultBits m ell width +
      (1 + (2 * totalQubits (registerParameters m ell width) + reloadXCount m ell width N)))

/-- Independent complete quantum time with one simultaneous reset correction layer. -/
def quantumTimeBound (m ell width N : Nat) : Nat :=
  compiledCircuitEventUnitDepth m ell width N +
    ((if totalQubits (registerParameters m ell width) = 0 then 0 else 1) +
      reloadXCount m ell width N)

end

end QuantumAlg.ShortDLP.CompiledMAU.RuntimeRound
