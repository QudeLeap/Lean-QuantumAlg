/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Counts.Attempt
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.PathResources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Counts
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.PositivePath
import all QuantumAlg.Core.Execution.Classical.Workspace.Positive

/-! # Paid selection and lexical scopes preserve per-attempt service bounds -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

private lemma positive_count_workspace {model : ExecutionModel} {outer inner : RuntimeCtx
      model.kind} {countWidth : Nat} (observe : CInputRef outer (.unsignedWord countWidth))
    (count : Nat) (event : Resource.Event model) (maximum : Nat)
    (environment : model.Environment) (move : Transport outer inner)
    (key : StorageKey) (shape : CShape) (fresh : key ∉ inner.keys)
    (code : Circuit model (inner.addWorkspace key shape fresh) (inner.addWorkspace key shape
      fresh))
    (holds : ∀ (Reference : Register) {H : Type} [Fintype H]
      (state : State (inner.addWorkspace key shape fresh) Reference (model.HiddenState × H)),
      (∀ row, 0 < (state.block row).mass →
        (row.1.read ((move.underWorkspace key shape fresh).liftInput observe)).toNat = count) →
      PositivePath code environment state (fun path =>
        ResourcePool.count event (code.resourcePool path) ≤ maximum)) :
    ∀ (Reference : Register) {H : Type} [Fintype H]
      (state : State inner Reference (model.HiddenState × H)),
      (∀ row, 0 < (state.block row).mass →
        (row.1.read (move.liftInput observe)).toNat = count) →
      PositivePath (Circuit.workspace inner key shape fresh code) environment state
        (fun path => ResourcePool.count event
          ((Circuit.workspace inner key shape fresh code).resourcePool path) ≤ maximum) := by
  intro Reference H finite state ready row positive
  obtain ⟨earlier, actual, live⟩ :=
    workspace_path_positive key shape fresh code environment state row positive
  let pushed := state.pushWorkspace key shape fresh
  have started : ∀ row, 0 < (pushed.block row).mass →
      (row.1.read ((move.underWorkspace key shape fresh).liftInput observe)).toNat = count := by
    intro row supported
    rw [Transport.liftInput_underWorkspace]
    exact State.pushWorkspace_positive_read state key shape fresh (move.liftInput observe)
      (fun value => value.toNat = count) ready row supported
  exact actual ▸ holds Reference pushed started earlier live

private lemma selected_checks_service_le {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {countWidth capacity count : Nat}
    (reads : RetryReads ctx countWidth) (rounds : Fin capacity → Circuit model ctx ctx)
    (environment : model.Environment) (fits : capacity ≤ 2 ^ countWidth)
    (within : count ≤ capacity) {inputShape outputShape : CShape}
    (op : ClassicalOp inputShape outputShape ctx ctx)
    (event : Resource.Event model) (off : ∀ label, .classicalOperation label ≠ event)
    (perAttempt : Nat)
    (each : ∀ slot path, ResourcePool.count event ((rounds slot).resourcePool path) ≤ perAttempt)
    (kept : ∀ slot : Fin capacity, ∀ (Ref : Register) {H : Type} [Fintype H]
      (before : State ctx Ref (model.HiddenState × H)) (value : Nat),
      fixedCount (model := model) reads before value →
      fixedCount (model := model) reads ((rounds slot).execute environment Ref before) value)
    {Reference : Register} {H : Type} [Fintype H]
    (state : State ctx Reference (model.HiddenState × H))
    (fixed : fixedCount (model := model) reads state count) :
    let sample := selectedSampling reads capacity Fin.val rounds
    let pack := BitWord.instruction (execution := model) op
    let code := sample.seq pack
    PositivePath code environment state (fun path =>
      ResourcePool.count event (code.resourcePool path) ≤ count * perAttempt) := by
  let sample := selectedSampling reads capacity Fin.val rounds
  let pack := BitWord.instruction (execution := model) op
  let Ready : ∀ {Ref : Register} {History : Type} [Fintype History],
      State ctx Ref (model.HiddenState × History) → Prop := fun _ => True
  have retained (slot : Fin capacity) (Ref : Register) {History : Type} [Fintype History]
      (before : State ctx Ref (model.HiddenState × History))
      (prior : fixedCount (model := model) reads before count) (_ : Ready before) :
      let after := (selectedSlot reads slot.val (rounds slot)).execute environment Ref before
      fixedCount (model := model) reads after count ∧ Ready after :=
    ⟨selectedSlot_retainsCount reads environment slot.val (rounds slot) (slot.isLt.trans_le fits)
      (kept slot) Ref before count prior, True.intro⟩
  dsimp only
  intro row live
  obtain ⟨predecessor, samePath, positive⟩ :=
    sequence_supported_first sample pack environment Reference state row live
  have selected := selectedSampling_prefix_count (model := model) reads capacity count rounds
    fits within environment (@Ready) retained Reference state fixed True.intro predecessor positive
  have exactCount : selectedCount reads capacity Fin.val rounds row.2.2.2.1 = count :=
    samePath ▸ selected
  have sampled := selectedSampling_nonclassical_count_le reads capacity Fin.val rounds event
    off perAttempt each row.2.2.2.1
  rw [exactCount] at sampled
  have packing := op_count_nonclassical event off op row.2.2.2.2
  refine (Circuit.resourcePool_count_seq sample pack event row.2.2.2).le.trans ?_
  rw [packing, Nat.add_zero]
  exact sampled

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
