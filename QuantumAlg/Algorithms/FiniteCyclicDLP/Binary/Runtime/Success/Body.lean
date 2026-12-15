/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Success.Recovery
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Program.Order
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Operands

/-! # The nontrivial body returns the checked result from its own retained sampling state -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution
open Geometry (ofProblem)

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

private lemma map_toPMF_of_observation {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference : Register} {H K Value : Type} [Fintype H] [Fintype K] [Fintype Value]
    (first : State ctx Reference H) (second : State ctx Reference K)
    (initial : first.IsNormalized) (final : second.IsNormalized)
    (firstRead secondRead : Store ctx → Value)
    (observed : observeStore first firstRead = observeStore second secondRead) :
    (first.toPMF initial).map (fun row => firstRead row.1) =
      (second.toPMF final).map (fun row => secondRead row.1) := by
  rw [← ExecutionState.toPMF_mapClassical, ← ExecutionState.toPMF_mapClassical]
  apply PMF.ext
  intro value
  simp only [ExecutionState.toPMF_apply]
  exact congrArg (fun (state : ExecutionState Value (ctx.register.prod Reference)) =>
    ENNReal.ofReal (state.block value).mass) observed

private lemma observe_two_sequences {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (first second third : Circuit model ctx ctx) (environment : model.Environment)
    (Reference : Register) {History Value : Type} [Fintype History] [Fintype Value]
    (state : State ctx Reference (model.HiddenState × History)) (read : Store ctx → Value) :
    observeStore ((first.seq (second.seq third)).execute environment Reference state) read =
      observeStore (third.execute environment Reference (second.execute environment Reference
        (first.execute environment Reference state))) read :=
  (observeStore_seq first (second.seq third) environment Reference state read).trans
    (observeStore_seq second third environment Reference
      (first.execute environment Reference state) read)

private def programOutput {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {Reference : Register} {H Value : Type} [Fintype H]
    (environment : model.Environment) (state : State ctx Reference (model.HiddenState × H))
    (normal : state.IsNormalized) (read : Store ctx → Value)
    (code : Circuit model ctx ctx) : PMF Value :=
  let after := code.execute environment Reference state
  (after.toPMF ((code.execute_mass environment Reference state).trans normal)).map
    (fun row => read row.1)

universe u

variable {G : Type u} [Group G] [Fintype G] (source : KnownOrderProblem G)
    {ctx : RuntimeCtx .quantum} {countWidth capacity : Nat}

private def samplingState (calibrate sampling : Circuit ((ofProblem source).model G) ctx ctx)
    {Reference : Register} {H : Type} [Fintype H]
    (state : State ctx Reference (((ofProblem source).model G).HiddenState × H)) :
    State ctx Reference (((ofProblem source).model G).HiddenState ×
      ((H × calibrate.Path) × sampling.Path)) :=
  let environment := sourceEnvironment (ofProblem source) source rfl
  sampling.execute environment Reference (calibrate.execute environment Reference state)

private lemma samplingState_matches (inputs : Inputs (ofProblem source) G ctx)
    (calibrate sampling : Circuit ((ofProblem source).model G) ctx ctx)
    (order : BorrowedRead inputs.order) (generator : BorrowedRead inputs.generator)
    (target : BorrowedRead inputs.target) (empty : ctx.borrowedQuantumWires = [])
    {Reference : Register} {H : Type} [Fintype H]
    (state : State ctx Reference (((ofProblem source).model G).HiddenState × H))
    (admitted : PositiveStores state (fun store => inputs.Matches store source)) :
    PositiveStores (samplingState source calibrate sampling state)
      (fun store => inputs.Matches store source) :=
  let environment := sourceEnvironment (ofProblem source) source rfl
  execute_keeps_matched_inputs inputs source rfl sampling environment order generator target empty
    Reference (calibrate.execute environment Reference state)
    (execute_keeps_matched_inputs inputs source rfl calibrate environment order generator target
      empty Reference state admitted)

/-- Actual calibration, actual sampling, and actual recovery compose with the same full history. -/
lemma rounds_original_output (nontrivial : source.order ≠ 1)
    (inputs : Inputs (ofProblem source) G ctx) (reads : RetryReads ctx countWidth)
    (samples : Fin capacity → CInputRef ctx (sampleShape (ofProblem source)))
    (output : CWriteRef ctx (.option (.unsignedWord (OrderPreparation.width source))))
    (calibrate sampling : Circuit ((ofProblem source).model G) ctx ctx)
    (orderAside : ControlAside reads inputs.order)
    (generatorAside : ControlAside reads inputs.generator)
    (targetAside : ControlAside reads inputs.target)
    (sampleAside : ∀ slot, ControlAside reads (samples slot))
    (capacityFits : capacity ≤ 2 ^ countWidth)
    (within : calibratedCount source ≤ capacity)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (((ofProblem source).model G).HiddenState × History))
    (normalized : state.IsNormalized) :
    let environment := sourceEnvironment (ofProblem source) source rfl
    let sampled := samplingState source calibrate sampling state
    let sampleNormal : sampled.IsNormalized :=
      (sampling.execute_mass environment Reference _).trans
        ((calibrate.execute_mass environment Reference state).trans normalized)
    PositiveStores sampled (fun store => inputs.Matches store source) →
    fixedCount (model := (ofProblem source).model G) reads sampled (calibratedCount source) →
    (sampled.toPMF sampleNormal).map (fun row => observedPrefix within
      (fun store slot => Reusable.observedOutcome source (store.read (samples slot))) row.1) =
        calibratedSampleLaw source →
    programOutput environment state normalized
      (fun store => store.read (.storage output.toCStorageRef))
      (calibrate.seq (sampling.seq (recover inputs reads capacity samples output))) =
      (calibratedSampleLaw source).map
        (calibratedRecoveredOutcome source nontrivial) := by
  let environment := sourceEnvironment (ofProblem source) source rfl
  dsimp only
  intro admitted paid law
  let recovery := recover inputs reads capacity samples output
  let body := calibrate.seq (sampling.seq recovery)
  let calibrated := calibrate.execute environment Reference state
  let sampled := sampling.execute environment Reference calibrated
  let sampleNormal : sampled.IsNormalized :=
    (sampling.execute_mass environment Reference calibrated).trans
      ((calibrate.execute_mass environment Reference state).trans normalized)
  let result := body.execute environment Reference state
  let direct := recovery.execute environment Reference sampled
  let resultNormal : result.IsNormalized :=
    (body.execute_mass environment Reference state).trans normalized
  let directNormal : direct.IsNormalized :=
    (recovery.execute_mass environment Reference sampled).trans sampleNormal
  let read : Store ctx → CShape.Value (.option (.unsignedWord (OrderPreparation.width source))) :=
    fun store => store.read (.storage output.toCStorageRef)
  have observe := observe_two_sequences calibrate sampling recovery environment Reference state
    read
  have trueLaw := recover_sampled_outputDistribution source nontrivial inputs reads samples output
    orderAside generatorAside targetAside sampleAside capacityFits within sampled sampleNormal
    admitted paid law
  exact (map_toPMF_of_observation result direct resultNormal directNormal read read observe).trans
    trueLaw

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
