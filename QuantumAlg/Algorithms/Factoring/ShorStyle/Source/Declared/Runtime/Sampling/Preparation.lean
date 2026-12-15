/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Placement
import all QuantumAlg.Core.Execution.Basis.Seeded.Allocation

/-! # The original Shor program's single physical zero preparation -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.Sampling

open Execution

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)

/-- Allocate the single actual bank by preparing every declared system in zero. -/
def prepare : Circuit (executionModel N) base (bankContext base noQuantum N) :=
  .prepareZero base base.canonicalFreshKey (layout N) base.canonicalFreshKey_fresh
    (allocationDisjoint base noQuantum N)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.Sampling
