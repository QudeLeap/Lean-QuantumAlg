/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.Measurement.Cells
import all QuantumAlg.Core.Execution.Measurement.Cells.Inputs
import all QuantumAlg.Core.Execution.State.Support

/-! # An actual phase allocation preserves reads on every supported record -/

namespace QuantumAlg.Factoring.ShorStyle.Rational

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private lemma retain_supported_input {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (environment : model.Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys) {readShape : CShape}
    (input : CInputRef ctx readShape) (property : readShape.Value → Prop)
    (before : ∀ entry, 0 < (state.block entry).mass → property (entry.1.read input))
    (entry : Store (ctx.addRetained key shape fresh) × (model.HiddenState × (History × Unit)))
    (positive : 0 < (((Circuit.retain (model := model) ctx key shape fresh).execute
      environment Reference state).block entry).mass) :
    property (entry.1.read (input.underRetained key shape fresh)) := by
  rw [Circuit.execute_retain] at positive
  obtain ⟨source, same, supported⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff state
      (fun item => (item.1.pushRetained key shape fresh, (item.2.1, (item.2.2, ()))))
      entry).mp positive
  rw [← congrArg Prod.fst same, Store.read_pushRetained_underRetained]
  exact before source supported

private lemma measurement_supported_input {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (environment : model.Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (dimension : ℕ+) (count : Nat) {shape : CShape} (input : CInputRef ctx shape)
    (property : shape.Value → Prop)
    (before : ∀ entry, 0 < (state.block entry).mass → property (entry.1.read input)) :
    let code := MeasurementCells.allocate (model := model) ctx dimension count
    ∀ entry, 0 < ((code.execute environment Reference state).block entry).mass →
      property (entry.1.read (MeasurementCells.liftInput dimension input count)) := by
  dsimp only
  induction count with
  | zero =>
      intro entry positive
      change 0 < (((Circuit.id (model := model) ctx).execute environment Reference
        state).block entry).mass at positive
      rw [Circuit.execute_id] at positive
      obtain ⟨source, same, supported⟩ :=
        (ExecutionState.mapClassical_block_mass_pos_iff state
          (fun item => (item.1, (item.2.1, (item.2.2, ())))) entry).mp positive
      rw [← congrArg Prod.fst same]
      exact before source supported
  | succ count induction =>
      let prior := MeasurementCells.context ctx dimension count
      let first := MeasurementCells.allocate (model := model) ctx dimension count
      let second := Circuit.retain (model := model) prior prior.canonicalFreshKey
        (.finite dimension) prior.canonicalFreshKey_fresh
      let afterFirst := first.execute environment Reference state
      let afterSecond := second.execute environment Reference afterFirst
      let retag (history : model.HiddenState × ((History × first.Path) × Unit)) :
          model.HiddenState × (History × (first.Path × Unit)) :=
        (history.1, (history.2.1.1, (history.2.1.2, history.2.2)))
      let read := MeasurementCells.liftInput dimension input count
      intro entry positive
      change 0 < ((first.seq second).execute environment Reference state |>.block entry).mass
        at positive
      rw [Circuit.execute_seq] at positive
      exact State.supported_store_mapHistory afterSecond retag
        (fun store =>
          property (store.read (MeasurementCells.liftInput dimension input (count + 1))))
        (fun item supported => retain_supported_input environment afterFirst prior.canonicalFreshKey
          (.finite dimension) prior.canonicalFreshKey_fresh read property induction item supported)
        entry positive

end

end QuantumAlg.Factoring.ShorStyle.Rational
