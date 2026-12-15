/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.NativePaths
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Operations

/-! # The complete native classical allowance includes the original group dispatch -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

universe u

/-- Public geometry and the finite group fix word and selector allowances before execution. -/
def classicalWorkBudget (geometry : Geometry) (G : Type u) [Group G] [Fintype G] : Nat :=
  nativeOperationBudget geometry G + capacity geometry * groupCheckControlLimit G
    geometry.phaseWidth

variable {G : Type u} [Group G] [Fintype G] (source : KnownOrderProblem G)

local notation "geom" => Geometry.ofProblem source
local notation "n" => Binary.groupWidth source
local notation "t" => OrderPreparation.width source
local notation "m" => Geometry.model geom G

/-- The same supported run path pays its own word work and its group checks' selector reserves. -/
lemma run_classicalWork_le (fits : n + 1 ≤ t) {Reference : Register}
    (input : OracleInput (m).classicalOracles (inputContext geom G) Reference)
    (admitted : InputAdmitted geom source (proofEnvironment source) input.caller.localState) :
    let code := (run geom G fits).code
    ∀ row, 0 < (((run geom G fits).execute (proofEnvironment source) Reference input.state).block
      row).mass →
      operationWork code row.2.2.2 + groupSelectionWork source fits row.2.2.2 ≤
        classicalWorkBudget geom G := by
  intro code row live
  exact Nat.add_le_add (run_nativeOperationWork_le geom G fits row.2.2.2)
    (run_groupSelectionWork_le source fits input admitted row live)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
