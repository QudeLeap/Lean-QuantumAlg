/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Charges
import all QuantumAlg.Core.Execution.Circuit.Switch
import all QuantumAlg.Core.Execution.Circuit.Switch.Bit
import all QuantumAlg.Core.Execution.Circuit.Support.Path
import all QuantumAlg.Core.Algorithm.AlgorithmRun.PositivePath
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Metrics.Resources
import all QuantumAlg.Core.Base.Depth.WeightedCost
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Supported
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Support
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Semantics
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Prefix.Resources

/-! # Charges for the branch selected on each supported input -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Classical

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Circuit.PathMetric

local instance {α : Type} : DecidableEq α := _root_.Classical.decEq α

lemma tagged_valid {A B : Type} [Fintype A] [Fintype B] {R : Register}
    (state : ExecutionState (A × B) R) (check : A → Prop)
    (valid : ∀ value, 0 < (state.block value).mass → check value.1) :
    let tagged := state.mapClassical (fun value => (value.1, (value.2, value.1)))
    ∀ entry, 0 < (tagged.block entry).mass → check entry.1 := by
  intro tagged entry positive
  obtain ⟨value, rfl, active⟩ := (ExecutionState.mapClassical_block_mass_pos_iff state
    (fun value => (value.1, (value.2, value.1))) entry).mp positive
  exact valid value active

section Large

attribute [local irreducible] SmallOrder.Preparation.code Circuit.resourcePool
  SmallOrder.Preparation.largeEnvelope classicalWork

private lemma large_decision_work {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {env : model.Environment}
    {R : Register} {H : Type} [Fintype H] {width scalar count : Nat}
    (record : CInputRef ctx (Input.shape width scalar)) (witness : Input.Witness width scalar)
    (state : State ctx R (model.HiddenState × H))
    (valid : ∀ value, 0 < (state.block value).mass → Input.valid witness (value.1.read record))
    (large : SmallOrder.cutoff scalar < witness.instanceData.subgroupOrder)
    {limit : Nat} (card : (SmallOrder.Preparation.largeEnvelope model width scalar count).card ≤
      limit)
    {path : (SmallOrder.Preparation.code (model := model) count record).Path}
    (active : (SmallOrder.Preparation.code (model := model) count record).PositivePath
      env state path) :
    classicalWork.charge (SmallOrder.Preparation.code (model := model) count record) path ≤ limit :=
  work_of_pool (code := SmallOrder.Preparation.code (model := model) count record)
    (path := path) (pool := SmallOrder.Preparation.largeEnvelope model width scalar count)
    (SmallOrder.Preparation.large_pool_le (model := model) (ctx := ctx)
      (environment := env) (Reference := R) (History := H) (path := path)
      count witness record state valid large active) card

lemma decision_after_tagging {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {env : model.Environment} {R : Register}
    {width scalar count : Nat}
    (record : CInputRef ctx (Input.shape width scalar)) (witness : Input.Witness width scalar)
    (state : ExecutionState (Store ctx × model.HiddenState) (Register.prod ctx.register R))
    (valid : ∀ value, 0 < (state.block value).mass → Input.valid witness (value.1.read record))
    (large : SmallOrder.cutoff scalar < witness.instanceData.subgroupOrder)
    {limit : Nat} (card : (SmallOrder.Preparation.largeEnvelope model width scalar count).card ≤
      limit)
    {path : (SmallOrder.Preparation.code (model := model) count record).Path}
    (active : (SmallOrder.Preparation.code (model := model) count record).PositivePath
      env (state.mapClassical (fun value => (value.1, (value.2, value.1)))) path) :
    classicalWork.charge (SmallOrder.Preparation.code (model := model) count record) path ≤ limit :=
  large_decision_work (model := model) (env := env) (ctx := ctx) (R := R)
    (H := Store ctx) (width := width) (scalar := scalar) (count := count)
    (path := path) record witness
    _ (tagged_valid (A := Store ctx) (B := model.HiddenState)
      (R := Register.prod ctx.register R) state (fun s => Input.valid witness (s.read record))
      valid)
    large card active


end Large

/-- A supported small order pays the prefix only. Its blank retained cells emit no events. -/
lemma small_decision_work {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {env : model.Environment}
    {R : Register} {H : Type} [Fintype H] {w s rows : Nat}
    (record : CInputRef ctx (Input.shape w s)) (witness : Input.Witness w s)
    (state : State ctx R (model.HiddenState × H))
    (valid : ∀ value, 0 < (state.block value).mass → Input.valid witness (value.1.read record))
    (small : witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff s)
    {path : (SmallOrder.Preparation.code (model := model) rows record).Path}
    (active : (SmallOrder.Preparation.code (model := model) rows record).PositivePath
      env state path) :
    classicalWork.charge (SmallOrder.Preparation.code (model := model) rows record) path ≤
      (SmallOrder.Prefix.envelope model w s).card := by
  obtain ⟨value, live, rfl⟩ := active
  obtain ⟨before, rfl, _⟩ := (SmallOrder.Preparation.Support.code_small_block_mass_pos_iff
    (model := model) rows witness record env R state valid small value).mp live
  let initial := SmallOrder.Prefix.code (model := model) record
  let rest := SmallOrder.Preparation.selected (model := model) rows
    (SmallOrder.Prefix.liftInput s record)
    (SmallOrder.Cutoff.flagRead (SmallOrder.Prefix.flagRef ctx s))
  let selected := (SmallOrder.Preparation.smallRecord (model := model) rows witness record
    env (before.1, before.2.1)).2
  have zero : rest.resourcePool selected.2 = 0 :=
    SmallOrder.Preparation.blank_pool (model := model) (SmallOrder.Prefix.post ctx s) w rows _
  have cost : classicalWork.charge rest selected.2 ≤ 0 :=
    work_of_pool (code := rest) (path := selected.2) zero.le le_rfl
  have tested := work_of_pool (code := initial) (path := selected.1)
    (SmallOrder.Prefix.code_pool_le (model := model) record selected.1) le_rfl
  exact (classicalWork.serial initial rest selected).trans_le (Nat.add_le_add tested cost)

variable {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
  (flag : CInputRef pre .bit) (yes no : Circuit model pre post)
  {left right : Nat} (yesBound : WorkWithin yes left) (noBound : WorkWithin no right)

include yesBound noBound in
lemma either_work :
    WorkWithin (Circuit.ifBit flag yes no) (max left right) := by
  intro path
  cases path with
  | inl p => exact (yesBound p).trans (le_max_left _ _)
  | inr p => exact (noBound p).trans (le_max_right _ _)

include yesBound noBound in
lemma supported_branch_work (env : model.Environment) (R : Register) {H : Type} [Fintype H]
    (state : State pre R (model.HiddenState × H)) (choice : Bool)
    (fixed : ∀ entry, 0 < (state.block entry).mass → (entry.1.read flag).toBool = choice)
    {path : (Circuit.ifBit flag yes no).Path}
    (active : (Circuit.ifBit flag yes no).PositivePath env state path) :
    classicalWork.charge (Circuit.ifBit flag yes no) path ≤ if choice then left else right := by
  obtain ⟨row, positive, rfl⟩ := active
  rw [Circuit.execute_ifBit_fixed flag yes no env R state choice fixed] at positive
  cases choice with
  | true =>
    obtain ⟨actual, rfl, _⟩ := (Circuit.switch_mapHistory_positive
      (yes.execute env R state) (fun entry => (entry.1, (entry.2.1, Sum.inl entry.2.2)))
      row).mp positive
    exact yesBound actual.2.2.2
  | false =>
    obtain ⟨actual, rfl, _⟩ := (Circuit.switch_mapHistory_positive
      (no.execute env R state) (fun entry => (entry.1, (entry.2.1, Sum.inr entry.2.2)))
      row).mp positive
    exact noBound actual.2.2.2

end

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Classical
