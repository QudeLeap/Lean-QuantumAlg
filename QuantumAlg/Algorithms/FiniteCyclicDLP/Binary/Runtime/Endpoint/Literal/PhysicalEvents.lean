/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Events.Counts
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Amplification
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Encoding
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Geometry
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Execution
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation

/-! # The independently verified binary solver's native quantum and service limits -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] (source : KnownOrderProblem G)

private def literalPhysicalEventBudget : ResourcePool ((Geometry.ofProblem source).model G) :=
  let n := groupWidth source
  let t := OrderPreparation.width source
  let k := sampleCount source
  let expansion := OrderExecution.canonicalExpansion source
  ResourcePool.ofCounts [
    (.oracle .ux, k),
    (.gate .singleQubit, k * (2 * OrderPreparation.singleQubitCount expansion +
      2 * (t + 3 * t.choose 2) + (t + t + n))),
    (.gate .cnot, k * (2 * OrderPreparation.cnotCount expansion +
      2 * (2 * t.choose 2 + 3 * (t / 2)))),
    (.classicalQuery .groupOperation, if source.order = 1 then 0 else k * (2 * t)),
    (.classicalQuery .reset, k),
    (.classicalQuery .equalityTest, k),
    (.preparation (2 : ℕ+), t + t + n),
    (.measurement (2 : ℕ+), (4608 * (n + 1)) * (4 * t + n))]

private lemma literal_physical_events_eq :
    literalPhysicalEventBudget source = physicalEventBudget source := rfl

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
