/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import QuantumAlg.Core.Execution.Classical.Pushforward.Source
import all QuantumAlg.Core.Execution.Measurement.Cells.Laws
import all QuantumAlg.Core.Execution.Classical.Composition
import all QuantumAlg.Core.Base.State.Density.Diagonal

/-! # Actual source witnesses through the retained output-cell allocation -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.PreparedReset

open Execution
noncomputable section

attribute [local instance] Classical.decEq

private lemma live_map_source {Original Returned : Type} {R : Register}
    [Fintype Original] [Fintype Returned] {decision : DecidableEq Returned}
    (state : ExecutionState Original R) (update : Original → Returned)
    (returned : Returned) (basis : R.Index)
    (live : ((@ExecutionState.mapClassical _ _ _ _ _ decision state update).block
      returned).matrix basis basis ≠ 0) :
    ∃ original, update original = returned ∧ (state.block original).matrix basis basis ≠ 0 := by
  exact @ExecutionState.mapClassical_matrix_entry_ne_zero_source Original Returned _ _
    decision R state update returned basis basis live

variable {model : ExecutionModel} (environment : model.Environment)
  {ctx : RuntimeCtx model.kind} (dimension : ℕ+) {Reference : Register}
  {History : Type} [Fintype History]
  (state : State ctx Reference (model.HiddenState × History))

/-- Each actual nonzero result has an actual incoming block with the same joint basis index. -/
private lemma live_allocated_source (count : Nat)
    (returned : Store (MeasurementCells.context ctx dimension count) ×
      (model.HiddenState ×
        (History × (MeasurementCells.allocate (model := model) ctx dimension count).Path)))
    (basis : ctx.register.Index) (reference : Reference.Index)
    (live : (((MeasurementCells.allocate (model := model) ctx dimension count).execute environment
      Reference state).block returned).matrix
        (MeasurementCells.basisEquiv ctx dimension count basis, reference)
        (MeasurementCells.basisEquiv ctx dimension count basis, reference) ≠ 0) :
    ∃ original : Store ctx × (model.HiddenState × History),
      MeasurementCells.pushStore dimension count original.1 = returned.1 ∧
        (state.block original).matrix (basis, reference) (basis, reference) ≠ 0 := by
  induction count with
  | zero =>
    simp only [MeasurementCells.allocate, Circuit.execute_id_mapClassical,
      MeasurementCells.basisEquiv, Equiv.refl_apply] at live
    obtain ⟨original, same, nonzero⟩ := live_map_source state
      (fun entry => (entry.1, (entry.2.1, (entry.2.2, ())))) returned (basis, reference) live
    exact ⟨original, congrArg Prod.fst same, nonzero⟩
  | succ count ih =>
    let mid := MeasurementCells.context ctx dimension count
    let key := mid.canonicalFreshKey
    let fresh := mid.canonicalFreshKey_fresh
    let allocated := MeasurementCells.allocate (model := model) ctx dimension count
    let prior := allocated.execute environment Reference state
    let retain := Circuit.retain (model := model) mid key (.finite dimension) fresh
    let after := retain.execute environment Reference prior
    let indexed := (MeasurementCells.basisEquiv ctx dimension count basis, reference)
    let associate (entry : Store (mid.addRetained key (.finite dimension) fresh) ×
        (model.HiddenState × ((History × allocated.Path) × Unit))) :=
      (entry.1, (entry.2.1, (entry.2.2.1.1, (entry.2.2.1.2, entry.2.2.2))))
    simp only [MeasurementCells.allocate, Circuit.execute_seq, State.mapHistory,
      MeasurementCells.basisEquiv] at live
    obtain ⟨middle, same, nonzero⟩ := live_map_source after associate returned indexed live
    dsimp only [after, retain] at nonzero
    rw [Circuit.execute_retain] at nonzero
    let push (entry : Store mid × (model.HiddenState × (History × allocated.Path))) :=
      (entry.1.pushRetained key (.finite dimension) fresh, (entry.2.1, (entry.2.2, ())))
    obtain ⟨earlier, written, before⟩ := live_map_source prior push middle indexed nonzero
    obtain ⟨original, pushed, initial⟩ := ih earlier before
    refine ⟨original, ?_, initial⟩
    change (MeasurementCells.pushStore dimension count original.1).pushRetained key
      (.finite dimension) fresh = returned.1
    rw [pushed]
    exact (congrArg Prod.fst written).trans (congrArg Prod.fst same)

end

end Query.Sparse.Source.PreparedReset
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
