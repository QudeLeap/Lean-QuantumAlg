/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Time
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.MeasurementState
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Reset.Support
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Selection.Support
import all QuantumAlg.Primitives.ZReset.Frame

/-! # Every untouched typed read survives the full original query and readout round -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

private def KeepsRead {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (code : Circuit model ctx ctx) (environment : model.Environment)
    {shape : CShape} (observed : CInputRef ctx shape) (valid : shape.Value → Prop) : Prop :=
  ∀ (Reference : Register) {History : Type} [Fintype History]
    (input : State ctx Reference (model.HiddenState × History)),
    (∀ entry, 0 < (input.block entry).mass → valid (entry.1.read observed)) →
      ∀ entry, 0 < ((code.execute environment Reference input).block entry).mass →
        valid (entry.1.read observed)

private lemma KeepsRead.seq {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (first second : Circuit model ctx ctx) (environment : model.Environment)
    {shape : CShape} (observed : CInputRef ctx shape) (valid : shape.Value → Prop)
    (keptFirst : KeepsRead first environment observed valid)
    (keptSecond : KeepsRead second environment observed valid) :
    KeepsRead (first.seq second) environment observed valid := by
  intro Reference History finite input prior entry positive
  obtain ⟨after, same, supported⟩ :=
    sequentialPrefix_positive first second environment Reference input entry positive
  have middle := keptFirst Reference input prior
  have read := keptSecond Reference (first.execute environment Reference input) middle
    after supported
  exact (congrArg Prod.fst same) ▸ read

private lemma KeepsRead.of_filter {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (code : Circuit model ctx ctx) (environment : model.Environment)
    {shape : CShape} (observed : CInputRef ctx shape) (valid : shape.Value → Prop)
    (commutes : ∀ (Reference : Register) {History : Type} [Fintype History]
      (input : State ctx Reference (model.HiddenState × History)) (value : shape.Value),
      ((code.execute environment Reference input).filterClassical
        (fun row => row.1.read observed = value)) =
      code.execute environment Reference
        (input.filterClassical (fun row => row.1.read observed = value))) :
    KeepsRead code environment observed valid := by
  intro Reference History finite input live result positive
  by_contra invalid
  let value := result.1.read observed
  have empty : (input.filterClassical (fun row => row.1.read observed = value)) =
      ExecutionState.zero := by
    apply ExecutionState.ext
    intro row
    by_cases selected : row.1.read observed = value
    · have contradict : ¬ 0 < (input.block row).mass :=
        fun supported => invalid ((congrArg valid selected).mp (live row supported))
      have gone := input.block_eq_zero_of_mass_eq_zero row
        (le_antisymm (le_of_not_gt contradict) (input.block row).mass_nonneg)
      simp only [ExecutionState.filterClassical_block, selected, ite_true, gone,
        ExecutionState.zero_block]
    · simp only [ExecutionState.filterClassical_block, selected, ite_false,
        ExecutionState.zero_block]
  have noOutcome := commutes Reference input value
  rw [empty, Circuit.switch_execute_zero] at noOutcome
  have retained := congrArg (fun state => state.block result) noOutcome
  simp only [ExecutionState.filterClassical_block, show result.1.read observed = value from rfl,
    ite_true, ExecutionState.zero_block] at retained
  rw [retained, DensityOperator.zero_mass] at positive
  exact (lt_irrefl 0) positive

private lemma KeepsRead.unitary {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    (code : UnitaryCircuit gates oracles ctx.quantumLayout)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    {shape : CShape} (read : CInputRef ctx shape) (valid : shape.Value → Prop) :
    KeepsRead (Circuit.unitary (allowAllocation := true) (operations := operations)
      (classicalOracles := services) code) environment read valid := by
  apply KeepsRead.of_filter
  intro Reference History finite state value
  simp only [Circuit.execute_unitary, ZReset.filter_map, ZReset.filter_applyUnitary]
  exact ExecutionState.executionState_mapClassical_congr_decision
    _ _ _ (fun _ => rfl) _ _

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {ctx : RuntimeCtx .quantum}
    (preparation : Circuit (geometry.model G) ctx ctx)
    (same : geometry.layout.wires = ctx.quantumLayout.wires)
    (qubits : ∀ wire : Fin ctx.systemCount, (ctx.quantumLayout.wire wire).dimension = 2)
    (readouts : List (ZReadout ctx)) (scratch : CWriteRef ctx (.finite 2))
    (environment : (geometry.model G).Environment)

/-- The actual full round maintains the caller's retry/order read if its own preparation does. -/
lemma roundWithPreparation_keepsRead {shape : CShape} (read : CInputRef ctx shape)
    (valid : shape.Value → Prop) (prepared : KeepsRead preparation environment read valid)
    (measuresElsewhere : ∀ item ∈ readouts, item.output.key ∉ read.storageKeys)
    (resetElsewhere : scratch.key ∉ read.storageKeys) :
    KeepsRead (roundWithPreparation preparation same qubits readouts scratch) environment read
      valid := by
  let query := queryCode (G := G) same
  let inverse := fourierCode (G := G) same
  let observe := observeCode (G := G) (geometry := geometry) readouts
  let clear := clearCode (G := G) (geometry := geometry) qubits scratch
  have queried : KeepsRead query environment read valid := KeepsRead.unitary _ _ _ _
  have transformed : KeepsRead inverse environment read valid := KeepsRead.unitary _ _ _ _
  have observed : KeepsRead observe environment read valid := by
    apply KeepsRead.of_filter
    intro Reference History finite state value
    exact readoutSequence_retained_read environment readouts read measuresElsewhere value
      Reference state
  have reset : KeepsRead clear environment read valid := by
    intro Reference History finite state live
    exact roundReset_preserves_read qubits scratch environment read resetElsewhere valid Reference
      state live
  exact KeepsRead.seq _ _ environment read valid
    (KeepsRead.seq _ _ environment read valid prepared queried)
    (KeepsRead.seq _ _ environment read valid transformed
      (KeepsRead.seq _ _ environment read valid observed reset))

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
