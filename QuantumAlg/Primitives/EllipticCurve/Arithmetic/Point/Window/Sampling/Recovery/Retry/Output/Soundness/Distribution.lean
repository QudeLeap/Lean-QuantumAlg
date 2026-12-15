/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Algorithm.AlgorithmRun.Effect
import all QuantumAlg.Core.Algorithm.AlgorithmRun.Effect.Store
import all QuantumAlg.Core.Algorithm.ExecutionState.Map
import all QuantumAlg.Core.Execution.Measurement.Effect

/-! # Support of a stored result after a certified circuit execution -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
noncomputable section

open Execution

namespace Sampling.Recovery

local instance {A : Type} : DecidableEq A := Classical.decEq A

private abbrev storedOutputRun {model : ExecutionModel}
    {pre final : RuntimeCtx model.kind} {shape : CShape}
    (code : Circuit model pre final) (read : CInputRef final shape) :
    AlgorithmRun model pre final shape :=
  ⟨code, Output.all final (.read read)⟩

private lemma stored_output_mass_at_read {model : ExecutionModel}
    {pre final : RuntimeCtx model.kind} {shape : CShape}
    (code : Circuit model pre final) (read : CInputRef final shape)
    (environment : model.Environment) {R : Register}
    (input : OracleInput model.classicalOracles pre R) (value : shape.Value) :
    let run := storedOutputRun code read
    let state := code.execute environment R (State.skip input.state)
    let reading (record : Store final × (model.HiddenState × (Unit × code.Path))) :=
      record.1.read read
    run.outputDistribution environment input value =
      ENNReal.ofReal ((state.mapClassical reading).block value).mass := by
  intro run state reading
  let indicator (store : Store final) : Effect (final.register.prod R) :=
    if store.read read = value then Effect.one _ else Effect.zero _
  have observed := AlgorithmRun.outputDistribution_apply_eq_effectWeight run environment input value
  have fromCode := AlgorithmRun.storedEffectWeight_eq_code_skip run environment input indicator
  have weighted : run.outputDistribution environment input value =
      ENNReal.ofReal (state.effectWeight (fun record => indicator record.1)) :=
    observed.trans (congrArg ENNReal.ofReal fromCode)
  exact weighted.trans (congrArg ENNReal.ofReal
    (ExecutionState.effectWeight_observed_mass state reading value))

private def StoredOutputRecords {model : ExecutionModel}
    {pre final : RuntimeCtx model.kind} {shape : CShape}
    (code : Circuit model pre final) (read : CInputRef final shape) (certifies : shape.Value → Prop)
    (environment : model.Environment) {R : Register}
    (input : OracleInput model.classicalOracles pre R) : Prop :=
  let state := code.execute environment R (State.skip input.state)
  ∀ entry, 0 < (state.block entry).mass → certifies (entry.1.read read)

/-- Reading a certified actual output cell preserves its property on the full output support. -/
private lemma stored_output_supported_of_records {model : ExecutionModel}
    {pre final : RuntimeCtx model.kind} {shape : CShape}
    (code : Circuit model pre final) (read : CInputRef final shape) (certifies : shape.Value → Prop)
    (environment : model.Environment) {R : Register}
    (input : OracleInput model.classicalOracles pre R)
    (checked : StoredOutputRecords code read certifies environment input) :
    ∀ value ∈ ((storedOutputRun code read).outputDistribution environment input).support,
      certifies value := by
  let run := storedOutputRun code read
  intro value supported
  let state := code.execute environment R (State.skip input.state)
  let reading (record : Store final × (model.HiddenState × (Unit × code.Path))) :=
    record.1.read read
  have probability := stored_output_mass_at_read code read environment input value
  have nonzero : ENNReal.ofReal ((state.mapClassical reading).block value).mass ≠ 0 := by
    rw [← probability]
    exact supported
  have assigned := ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr nonzero)
  obtain ⟨record, reads, live⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff state reading value).mp assigned
  change ∀ entry, 0 < (state.block entry).mass → certifies (entry.1.read read) at checked
  exact reads ▸ checked record live

end Sampling.Recovery

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
