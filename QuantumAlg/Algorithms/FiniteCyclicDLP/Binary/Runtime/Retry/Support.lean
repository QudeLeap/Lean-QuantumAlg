/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Retry
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Start
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-! # The real paid count on supported execution blocks -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution RetryController

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {caller : RuntimeCtx .quantum}

private lemma value_of_mapped_support {Source Result : Type}
    [Fintype Source] [Fintype Result] [DecidableEq Result] {Reference : Register}
    (state : ExecutionState Source Reference) (update : Source → Result) (entry : Result)
    (readValue : Result → Nat) (value : Nat)
    (correct : ∀ original, 0 < (state.block original).mass → readValue (update original) = value)
    (positive : 0 < ((state.mapClassical update).block entry).mass) :
    readValue entry = value := by
  obtain ⟨original, rfl, priorPositive⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff state update entry).mp positive
  exact correct original priorPositive

/-- Every positive output block of the real controller carries the same paid count for a
definite original input fiber. -/
lemma paidCount_supported (inputs : Inputs geometry G caller) (source : KnownOrderProblem G)
    (nontrivial : source.order ≠ 1) (retry : Frame caller geometry.orderWidth geometry.phaseWidth)
    (distinct : retry.keys.Nodup) (environment : (geometry.model G).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State caller Reference ((geometry.model G).HiddenState × History))
    (bound : ∀ entry, 0 < (state.block entry).mass → inputs.Matches entry.1 source)
    (entry : Store caller × ((geometry.model G).HiddenState ×
      (History × (RetryController.into (model := geometry.model G) inputs.order retry).Path)))
    (positive : 0 < (((RetryController.into (model := geometry.model G) inputs.order retry).execute
      environment Reference state).block entry).mass) :
    (entry.1.read (.storage retry.count.toCStorageRef)).toNat =
      cappedRetryCount source.order geometry.orderWidth geometry.phaseWidth := by
  classical
  let step := fun original : Store caller × ((geometry.model G).HiddenState × History) =>
    let result := RetryController.intoRecord (model := geometry.model G) inputs.order retry
      (original.1, original.2.1)
    (result.1.1, (result.1.2, (original.2.2, result.2)))
  let readValue : Store caller × ((geometry.model G).HiddenState ×
      (History × (RetryController.into (model := geometry.model G) inputs.order retry).Path)) →
      Nat := fun result => (result.1.read (.storage retry.count.toCStorageRef)).toNat
  have represented : ∀ original, 0 < (state.block original).mass →
      readValue (step original) = cappedRetryCount source.order geometry.orderWidth
        geometry.phaseWidth := by
    intro original priorPositive
    dsimp only [readValue, step]
    exact (paidCount_readback inputs source nontrivial retry original.1
      (bound original priorPositive) original.2.1 distinct).1
  have mapped : 0 < ((state.mapClassical step).block entry).mass := by
    rw [RetryController.into_execute] at positive
    exact positive
  exact value_of_mapped_support state step entry readValue _ represented mapped

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
