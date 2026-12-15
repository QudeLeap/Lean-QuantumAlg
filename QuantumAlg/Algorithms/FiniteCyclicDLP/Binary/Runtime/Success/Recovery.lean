/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Full
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Original.Probability

/-! # Recovery of the actual sampled prefix yields the source success probability -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalRoutines.FiniteCyclicDLP
open Geometry (ofProblem)

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

universe u

variable {G : Type u} [Group G] [Fintype G] (source : KnownOrderProblem G)
    {ctx : RuntimeCtx .quantum} {countWidth capacity : Nat}

private abbrev calibratedSampleLaw :=
  PMF.independentReplicateVector (Binary.outcomePMF source
    (OrderExecution.canonicalExpansion source)) (calibratedCount source)

/-- The genuine recovery code maps the retained sampled state to the original checked output law. -/
lemma recover_sampled_outputDistribution (nontrivial : source.order ≠ 1)
    (inputs : Inputs (ofProblem source) G ctx) (reads : RetryReads ctx countWidth)
    (samples : Fin capacity → CInputRef ctx (sampleShape (ofProblem source)))
    (output : CWriteRef ctx (.option (.unsignedWord (OrderPreparation.width source))))
    (orderAside : ControlAside reads inputs.order)
    (generatorAside : ControlAside reads inputs.generator)
    (targetAside : ControlAside reads inputs.target)
    (sampleAside : ∀ slot, ControlAside reads (samples slot))
    (capacityFits : capacity ≤ 2 ^ countWidth)
    (within : calibratedCount source ≤ capacity)
    {Reference : Register} {History : Type} [Fintype History]
    (sampled : State ctx Reference (((ofProblem source).model G).HiddenState × History))
    (normalized : sampled.IsNormalized)
    (admitted : ∀ row, 0 < (sampled.block row).mass → inputs.Matches row.1 source)
    (paid : fixedCount (model := (ofProblem source).model G) reads sampled (calibratedCount source))
    (sampleLaw : (sampled.toPMF normalized).map (fun row =>
      observedPrefix within (fun store slot => Reusable.observedOutcome source
        (store.read (samples slot))) row.1) =
      calibratedSampleLaw source) :
    let environment := sourceEnvironment (ofProblem source) source rfl
    let code := recover inputs reads capacity samples output
    let after := code.execute environment Reference sampled
    let normal : after.IsNormalized :=
      (code.execute_mass environment Reference sampled).trans normalized
    (after.toPMF normal).map (fun row => row.1.read (.storage output.toCStorageRef)) =
      (calibratedSampleLaw source).map
        (calibratedRecoveredOutcome source nontrivial) := by
  let count := calibratedCount source
  let environment := sourceEnvironment (ofProblem source) source rfl
  let code := recover inputs reads capacity samples output
  let spec := BinaryEndpoint.recoverySpec source nontrivial
  let outcomes (store : Store ctx) := observedPrefix within
    (fun store slot => Reusable.observedOutcome source (store.read (samples slot))) store
  let after := code.execute environment Reference sampled
  let read := CInputRef.storage output.toCStorageRef
  have normal : after.IsNormalized := (code.execute_mass environment Reference sampled).trans
    normalized
  let quantum := environment.quantum
  obtain ⟨record, run, readsOutput⟩ := recover_originalRecord source spec rfl inputs reads samples
    output orderAside generatorAside targetAside sampleAside capacityFits quantum
  have exactEnvironment : recoveryEnvironmentAt quantum = environment := rfl
  rw [exactEnvironment] at run
  have actual : after.mapClassical (fun row => row.1.read read) =
      sampled.mapClassical (fun row => calibratedRecoveredOutcome source nontrivial
        (outcomes row.1)) := by
    change (code.execute environment Reference sampled).mapClassical
      (fun row => row.1.read read) = _
    rw [run Reference sampled, ExecutionState.executionState_mapClassical_comp_instances
      (result := Classical.decEq _)]
    apply ExecutionState.mapClassical_congr_on_positive
    intro row live
    have computed := readsOutput (row.1, row.2.1) count within (admitted row live) (paid row live)
    refine computed.trans ?_
    unfold calibratedRecoveredOutcome
    apply congrArg (OrderRecovery.Native.recoveryValue source spec count)
    funext index
    rw [OrderEndpoint.rawSamples_get]
    unfold outcomes observedPrefix
    rw [List.Vector.get_ofFn]
    exact (OrderEndpoint.rawSample_observed source (row.1.read
      (samples (Fin.castLE within index)))).symm
  dsimp only
  rw [← sampleLaw, PMF.map_comp]
  have first := ExecutionState.toPMF_mapClassical after normal (fun row => row.1.read read)
  have second := ExecutionState.toPMF_mapClassical sampled normalized
    (fun row => calibratedRecoveredOutcome source nontrivial (outcomes row.1))
  refine first.symm.trans (Eq.trans ?_ second)
  apply PMF.ext
  intro value
  simp only [ExecutionState.toPMF_apply, actual]

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
