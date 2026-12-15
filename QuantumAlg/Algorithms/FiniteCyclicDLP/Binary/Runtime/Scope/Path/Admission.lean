/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Facts
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Original.PathResources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Original.Time
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Original.Counts
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Counts

/-! # The actual sampling scope preserves readiness across each selected slot -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace RetryController
open Geometry (ofProblem)

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] (source : KnownOrderProblem G)

private def originalCnotRound : Nat :=
  let t := OrderPreparation.width source
  2 * OrderPreparation.cnotCount (OrderExecution.canonicalExpansion source) +
    2 * (2 * t.choose 2 + 3 * (t / 2))

private def originalSingleRound : Nat :=
  let t := OrderPreparation.width source
  2 * OrderPreparation.singleQubitCount (OrderExecution.canonicalExpansion source) +
    2 * (t + 3 * t.choose 2) + (2 * t + groupWidth source)

private def scopedRoundAt {inner : RuntimeCtx .quantum}
    (stage : ScopedRounds (ofProblem source) G inner)
    (slot : Fin (capacity (ofProblem source))) : Circuit ((ofProblem source).model G) inner inner :=
  roundWithPreparation stage.preparation stage.same stage.qubits (List.ofFn (stage.readouts slot))
    stage.reset

private abbrev scopedPhysicalRounds (fits : groupWidth source + 1 ≤ OrderPreparation.width source) :
    Fin (capacity (ofProblem source)) →
      Circuit ((ofProblem source).model G) (seedContext source) (seedContext source) :=
  scopedRoundAt source (actualScope (ofProblem source) G fits)

private lemma canonicalSupportedPrep (fits : groupWidth source + 1 ≤ OrderPreparation.width source)
    (within : source.order < 2 ^ (groupWidth source + 1)) :
    let stage := actualScope (ofProblem source) G fits
    SupportedPreparationResources (proofEnvironment source) stage.inputs.order
      source.order_pos (Transport.id (seedContext source)) stage.preparation ∧
      zeroPreparationQuery (ofProblem source) G stage.preparation := by
  let geom := ofProblem source
  let actual := (actualScopeFrame geom G).2
  let stage := actualScope geom G fits
  let kept := RetainedCells.entryPrefix (measured geom G) (resultShapes geom) ++
    readoutPrefix geom G (capacity geom)
  let after := (inputContext geom G).entries
  let before := ownedWorkspacePrefix actual.extension ++ kept
  have owned : (seedContext source).entries = before ++ .ownedLayout ⟨3⟩ geom.layout :: after :=
    actual.extension.preservesEntry _ _ _ (result_entries geom G)
  exact ⟨prepareOwned_supported_resources geom G before after ⟨3⟩ owned stage.inputs.order
      fits source.order_pos within (proofEnvironment source),
    prepareOwned_query_zero geom G before after ⟨3⟩ owned stage.inputs.order fits⟩

private lemma samplingPathClosure (nontrivial : source.order ≠ 1)
    (fits : groupWidth source + 1 ≤ OrderPreparation.width source)
    (within : source.order < 2 ^ (groupWidth source + 1)) :
    let stage := actualScope (ofProblem source) G fits
    SamplingPathAdmission stage.reads (proofEnvironment source) (scopedPhysicalRounds source fits)
      (calibratedCount source) (fun {_} {_} _ =>
        SamplingReady source stage.inputs.order stage.reads (calibratedCount source)) := by
  let geom := ofProblem source
  let count := calibratedCount source
  let actual := (actualScopeFrame geom G).2
  let stage := actualScope geom G fits
  let readouts := canonicalReadoutCells source
  have keys := canonicalScope_slotRefs source fits
  obtain ⟨path, operator⟩ := scopedRoundsAt_prepare_record geom G fits actual.cells actual.distinct
    actual.transport actual.same actual.extension source.order_pos within (proofEnvironment source)
  have fitsSlots : capacity geom ≤ 2 ^ countBits (groupWidth source) :=
    (Nat.lt_size_self _).le
  refine ⟨fitsSlots, cappedRetryCount_le_capacity source nontrivial, ?_, ?_⟩
  · intro slot Ref History finite state started
    exact ready_after_comparison source.order stage.inputs.order (proofEnvironment source)
      stage.reads count
      slot.val keys.orderApart.1 keys.orderApart.2.1 (seedContext source).quantumLayout.zeroLabel
      state started
  · intro slot Ref History finite state _ started
    let native := nativeReadout geom stage.same (readouts slot)
    let measurements := List.ofFn (stage.readouts slot)
    have actualList : measurements = List.ofFn native := (canonicalScope_samples source fits slot).1
    have avoids {shape : CShape} (read : CInputRef (seedContext source) shape)
        (outside : ∀ bit, (readouts slot bit).key ∉ read.storageKeys) :
        ∀ item ∈ measurements, item.output.key ∉ read.storageKeys := by
      intro item present
      rw [actualList] at present
      obtain ⟨bit, rfl⟩ := List.mem_ofFn.mp present
      have key : (native bit).output.key = (readouts slot bit).key :=
        QubitReadouts.readout_key _ _ _
      rw [key]
      exact outside bit
    have continued := selectedSlot_original_ready source.order stage.same stage.preparation
      stage.inputs.order (proofEnvironment source) path (fun _ => sourcePreparation stage.same
        source.order_pos
        within fits (Binary.Oracle.interpretation source)) operator stage.qubits stage.reset
      measurements stage.reads count slot.val (slot.isLt.trans_le fitsSlots) keys.orderApart.1
      keys.orderApart.2.1 (avoids stage.reads.count (keys.countCellApart slot))
      (avoids stage.inputs.order (keys.orderCellApart slot)) keys.countResetApart
        keys.orderApart.2.2
      state started
    exact ⟨continued.countValue, continued⟩

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
