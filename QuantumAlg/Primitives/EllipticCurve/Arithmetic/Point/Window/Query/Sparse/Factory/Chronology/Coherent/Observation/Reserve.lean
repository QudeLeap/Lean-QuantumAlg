/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Measurement.Cells.Laws
import all QuantumAlg.Core.Execution.Circuit.FixedBasis
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Workspace

/-! # Reserving the actual homogeneous measurement bank commutes with reference trace -/

namespace QuantumAlg.Execution.MeasurementCells

open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
  (environment : model.Environment) (Reference Frame : Register)
  {History : Type} [Fintype History]
  (state : State ctx (Frame.prod Reference) (model.HiddenState × History))

private lemma retain_forget_reference (key : StorageKey) (shape : CShape)
    (fresh : key ∉ ctx.keys) :
    let code := Circuit.retain (model := model) ctx key shape fresh
    code.execute environment Reference state.forgetReferenceFrame =
      (code.execute environment (Frame.prod Reference) state).forgetReferenceFrame := by
  intro code
  unfold code
  rw [Circuit.execute_retain, Circuit.execute_retain]
  exact classical_trace state (fun entry =>
    (entry.1.pushRetained key shape fresh, (entry.2.1, (entry.2.2, ()))))

private lemma reserve_forget_reference (dimension : ℕ+) (count : Nat) :
    let code := MeasurementCells.allocate (model := model) ctx dimension count
    code.execute environment Reference state.forgetReferenceFrame =
      (code.execute environment (Frame.prod Reference) state).forgetReferenceFrame := by
  induction count with
  | zero =>
      dsimp only [MeasurementCells.allocate]
      rw [Circuit.execute_id_mapClassical, Circuit.execute_id_mapClassical]
      exact classical_trace state (fun entry => (entry.1, (entry.2.1, (entry.2.2, ()))))
  | succ count ih =>
      let middle := MeasurementCells.context ctx dimension count
      let first := MeasurementCells.allocate (model := model) ctx dimension count
      let key := middle.canonicalFreshKey
      let fresh := middle.canonicalFreshKey_fresh
      let last := Circuit.retain (model := model) middle key (.finite dimension) fresh
      change (first.seq last).execute environment Reference state.forgetReferenceFrame =
        ((first.seq last).execute environment (Frame.prod Reference) state).forgetReferenceFrame
      rw [Circuit.execute_seq, Circuit.execute_seq, ih]
      have after := retain_forget_reference environment Reference Frame
        (first.execute environment (Frame.prod Reference) state) key (.finite dimension) fresh
      rw [after]
      dsimp only [State.mapHistory]
      exact classical_trace _ _

attribute [local instance] Classical.decEq

private def reservePath {model : ExecutionModel} (ctx : RuntimeCtx model.kind) (dimension : ℕ+) :
    (count : Nat) → (MeasurementCells.allocate (model := model) ctx dimension count).Path
  | 0 => ()
  | count + 1 => (reservePath ctx dimension count, ())

private abbrev retainedSingleton {C : Type} [Fintype C] {R : Register}
    (record : C) (density : DensityOperator R) : ExecutionState C R :=
  @ExecutionState.ofValue C _ R (Classical.decEq C) record density

private lemma map_retained_singleton {C D : Type} [Fintype C] [Fintype D]
    {R : Register} {decision : DecidableEq D}
    (record : C) (density : DensityOperator R) (update : C → D) :
    @ExecutionState.mapClassical C D _ _ R decision (retainedSingleton record density) update =
      retainedSingleton (update record) density := by
  have remap : @ExecutionState.mapClassical C D _ _ R decision
        (retainedSingleton record density) update =
      @ExecutionState.mapClassical C D _ _ R (Classical.decEq D)
        (retainedSingleton record density) update :=
    ExecutionState.executionState_mapClassical_congr _ rfl
  exact remap.trans (Circuit.mapClassical_single (Classical.decEq C) (Classical.decEq D)
    record density update)

private lemma reserve_pure_record (dimension : ℕ+) (count : Nat)
    (original : Store ctx × (model.HiddenState × History)) (basis : ctx.register.Index)
    (reference : NormalizedVector Reference) :
    ((MeasurementCells.allocate (model := model) ctx dimension count).execute environment Reference
      (retainedSingleton original (DensityOperator.ofPure
        (NormalizedVector.prodTensor (NormalizedVector.ket basis) reference)))) =
    retainedSingleton
      (MeasurementCells.pushStore dimension count original.1,
        (original.2.1, (original.2.2, reservePath (model := model) ctx dimension count)))
      (DensityOperator.ofPure (NormalizedVector.prodTensor
        (NormalizedVector.ket (MeasurementCells.basisEquiv ctx dimension count basis))
        reference)) := by
  induction count with
  | zero =>
      simp only [MeasurementCells.allocate, MeasurementCells.pushStore, reservePath,
        MeasurementCells.basisEquiv, Equiv.refl_apply, Circuit.execute_id_mapClassical,
        map_retained_singleton]
  | succ count ih =>
      dsimp only [MeasurementCells.allocate, MeasurementCells.pushStore, reservePath,
        MeasurementCells.basisEquiv]
      rw [Circuit.execute_seq, ih, Circuit.execute_retain]
      simp only [State.mapHistory, map_retained_singleton]

end

end QuantumAlg.Execution.MeasurementCells
