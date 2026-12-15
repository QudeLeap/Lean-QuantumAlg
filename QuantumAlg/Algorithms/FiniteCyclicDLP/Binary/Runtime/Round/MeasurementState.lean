/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round
import all QuantumAlg.Primitives.ZReset.Frame

/-! # Actual phase readout preserves every unmodified classical input block -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data
local instance (p : Prop) : Decidable p := Classical.propDecidable p

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry}
    {ctx : RuntimeCtx .quantum} (environment : (geometry.model G).Environment)

local notation "instrument" => fun item : ZReadout ctx =>
  Circuit.measureZ (allowAllocation := true)
    (gates := AlgorithmGate.Ratio.model 1 (geometry.orderWidth + 1))
    (oracles := geometry.oracleModel) (operations := BitWord.model)
    (classicalOracles := ClassicalFiniteGroupOracle.model G)
    (ZReadout.wire item) (ZReadout.output item)

private lemma measure_retained_read
    (item : ZReadout ctx) {shape : CShape} (observed : CInputRef ctx shape)
    (separate : item.output.key ∉ observed.storageKeys) (value : shape.Value)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference ((geometry.model G).HiddenState × History)) :
    (((instrument item).execute
      environment Reference state).filterClassical (fun entry => entry.1.read observed = value)) =
      (instrument item).execute environment Reference
        (state.filterClassical (fun entry => entry.1.read observed = value)) := by
  simp only [Circuit.execute_measureZ, ZReset.filter_map]
  simp only [Store.read_write_of_not_mem_storageKeys _ item.output _ observed separate]
  congr 1
  exact ZReset.filter_measureZ
    (C := Store ctx × ((geometry.model G).HiddenState × History))
    (Outcome := Fin (ctx.quantumLayout.wire item.wire).dimension)
    (R := ctx.register.prod Reference) state
    (fun basis => basis.1 item.wire) (fun entry => entry.1.read observed = value)

/-- Every read whose cells avoid the true phase destinations commutes with the recorded
measurements, including the live count used for the next attempt. -/
lemma readoutSequence_retained_read (readouts : List (ZReadout ctx))
    {shape : CShape} (observed : CInputRef ctx shape)
    (separate : ∀ item ∈ readouts, item.output.key ∉ observed.storageKeys)
    (value : shape.Value) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference ((geometry.model G).HiddenState × History)) :
    let measured : Circuit (geometry.model G) ctx ctx := Circuit.measurementSequence readouts
    ((measured.execute environment Reference state).filterClassical
      (fun entry => entry.1.read observed = value)) =
      measured.execute environment Reference
        (state.filterClassical (fun entry => entry.1.read observed = value)) := by
  induction readouts generalizing Reference History with
  | nil =>
    dsimp only [Circuit.measurementSequence]
    rw [Circuit.execute_id, Circuit.execute_id]
    exact ZReset.filter_map state
      (fun entry : Store ctx × ((geometry.model G).HiddenState × History) =>
        (entry.1, (entry.2.1, (entry.2.2, ()))))
      (fun entry => entry.1.read observed = value)
  | cons head tail ih =>
    exact ZReset.filter_seq (allowAllocation := true) (environment := environment) (instrument head)
      (Circuit.measurementSequence tail) (fun store => store.read observed = value)
      (fun ref {_} _ => measure_retained_read environment head observed
        (separate head (.head tail)) value ref)
      (fun ref {_} _ current =>
        ih (fun item member => separate item (.tail head member)) ref current)
      Reference state

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
