/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Model.BitWord
import all QuantumAlg.Components.GateModel.Algorithm
import all QuantumAlg.Core.Base.Accounting.ClassicalWeight
import all QuantumAlg.Core.Base.Accounting.Weighted
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting

/-! # The classical weight of the inserted native block -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.Insertion

noncomputable section

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)

private lemma native_classical_weight :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (body.eventCost BitWord.model services) = 0 := by
  apply ResourcePool.weightedCount_eq_zero_of_mem
  intro event present
  cases event with
  | classicalOperation coordinate =>
      have absent := UnitaryCircuit.unitaryCircuit_event_count_classical_context body
        BitWord.model services (.classicalOperation coordinate)
      exact False.elim ((Multiset.count_eq_zero.mp absent) present)
  | _ => rfl

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.Insertion
