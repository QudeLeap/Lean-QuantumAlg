/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.GateModel.Algorithm.Resources.NonGate
import all QuantumAlg.Core.Execution.Restart.PathMetric
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Metrics.Resources

/-! # Non-gate allowances of guarded attempts and one fixed terminal -/

namespace QuantumAlg.AlgorithmGate.NonGateBound

noncomputable section

open Execution

variable {ops : ClassicalOpModel} {services : ClassicalOracleModel}
  {pre live post : RuntimeCtx .quantum}

/-- The list of native event coordinates is arbitrary, including width-dependent labels. -/
lemma retry
    {first : Circuit (.quantum model .empty ops services) pre live}
    {pending : Circuit (.quantum model .empty ops services) live live}
    {terminal : Circuit (.quantum model .empty ops services) live post}
    {start next finish : ResourcePool (.quantum model .empty ops services)}
    (later : Nat) (opening : NonGateBound first start) (step : NonGateBound pending next)
    (closing : NonGateBound terminal finish) :
    NonGateBound ((first.seq (Circuit.forRange later fun _ => pending)).seq terminal)
      ((start + ResourcePool.scale later next) + finish) := by
  intro event valid path
  rw [ResourcePool.count_add, ResourcePool.count_add, ResourcePool.count_scale]
  have bound := (Circuit.PathMetric.eventCount event).retry_le first pending terminal later
    (ResourcePool.count event next) (ResourcePool.count event finish)
    (step event valid) (closing event valid) path
  exact bound.trans (Nat.add_le_add_right (Nat.add_le_add_right
    (opening event valid path.1.1) _) _)

end

end QuantumAlg.AlgorithmGate.NonGateBound
