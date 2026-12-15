/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery.Control
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Record

/-!
# Genuine complete recovery record through the round's actual fourteen lexical cells

The existing workspace runtime returns the stored candidate, chronological
path and full quantum-reference state. Its body receives the same modulus,
stored sampler parameter and packed phase that the actual observation wrote.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound

open Execution ClassicalWorkspace

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- The actual scoped recovery has a full deterministic caller record and external Reference. -/
lemma recover_record {ctx : RuntimeCtx .quantum} {width : Nat}
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (parameter : CInputRef ctx (ParameterShape width))
    (phase : CInputRef ctx (.bits (2 * width)))
    (output : CWriteRef ctx (.option (.unsignedWord width)))
    (environment : (CapacityQuery.model width).Environment) :
    ∃ step : Store ctx × (CapacityQuery.model width).HiddenState →
      (Store ctx × (CapacityQuery.model width).HiddenState) ×
        (recover modulus parameter phase output).Path,
      ∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History)),
        (recover modulus parameter phase output).execute environment Reference state =
          state.mapClassical (fun entry =>
            let actual := step (entry.1, entry.2.1)
            (actual.1.1, (actual.1.2, (entry.2.2, actual.2)))) := by
  apply withCellsFrom_hasRecord (model := CapacityQuery.model width) environment
    (Transport.id ctx) (fields width) (recoverBody modulus parameter phase output)
  intro inner cells _ transport _
  let localRefs := refs cells transport modulus parameter phase output
  refine ⟨Circuit.preserveHiddenRecord (model := CapacityQuery.model width)
    (CapacityRecovery.step (model := CapacityQuery.model width) localRefs), ?_⟩
  intro reference history _ input
  exact (CapacityRecovery.code_execute localRefs environment reference input).trans
    (ExecutionState.executionState_mapClassical_congr _ rfl)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound
