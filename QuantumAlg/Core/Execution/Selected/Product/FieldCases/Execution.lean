/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Selected.Product.FieldCases
import all QuantumAlg.Core.Execution.Selected.Product.Tag
import all QuantumAlg.Core.Execution.Selected.WordTree.Execution
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.Circuit.History
import all QuantumAlg.Core.Execution.Circuit.History.Selection
import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Core.Execution.State.History.Selection
import all QuantumAlg.Core.Execution.Classical.MapLaws
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Execution.Classical.Branch

/-! # Exact raw-product execution on arbitrary correlated input blocks -/

namespace QuantumAlg.Circuit.ProductFieldCases

open Execution ProductTag

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {model : ExecutionModel} {pre post : RuntimeCtx model.kind} {allowAllocation : Bool}
  {width : Nat}

private abbrev tags (parameter : CInputRef pre (Parameter width)) :=
  ProductTag.trailing (model := model) (allowAllocation := allowAllocation) parameter

private def rawValue (first : Fin (2 ^ width)) (rest : Bool × Fin (2 ^ width)) :
    (Parameter width).Value :=
  .product (.unsignedWord first) (.product (.bit rest.1) (.unsignedWord rest.2))

private lemma rawValue_eta (raw : (Parameter width).Value) :
    rawValue (ProductTag.wordIndex raw.first)
      (raw.second.first.toBool, ProductTag.wordIndex raw.second.second) = raw := by
  cases raw with
  | product first rest =>
    cases rest with
    | product flag last =>
      cases first
      cases flag
      cases last
      rfl

private lemma raw_fiber (parameter : CInputRef pre (Parameter width)) (store : Store pre)
    (label : WordTree.Label width) (tag : (tags (model := model)
      (allowAllocation := allowAllocation) parameter).Path) :
    (WordTree.readLabel width (firstInput parameter) store = label ∧
      ProductTag.trailingRecord parameter store = tag) ↔
      store.read parameter = rawValue (wordEquiv width label)
        (ProductTag.trailingPath parameter tag) := by
  constructor
  · rintro ⟨head, rest⟩
    have first := (first_read parameter store).symm.trans (congrArg (wordEquiv width) head)
    have tail := (ProductTag.trailingPath_record parameter store).symm.trans
      (congrArg (ProductTag.trailingPath parameter) rest)
    exact (rawValue_eta _).symm.trans (congrArg₂ rawValue first tail)
  · intro same
    refine ⟨(wordEquiv width).injective ?_, (ProductTag.trailingPath parameter).injective ?_⟩
    · exact (first_read parameter store).trans
        (congrArg (fun raw => ProductTag.wordIndex raw.first) same)
    · exact (ProductTag.trailingPath_record parameter store).trans
        (congrArg (fun raw => (raw.second.first.toBool, ProductTag.wordIndex raw.second.second))
          same)

private lemma select_exact_raw (parameter : CInputRef pre (Parameter width))
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State pre Reference (model.HiddenState × History))
    (label : WordTree.Label width) (tag : (tags (model := model)
      (allowAllocation := allowAllocation) parameter).Path) :
    (WordTree.labelFiber width (firstInput parameter)
        ((tags parameter).execute environment Reference state) label).selectHistory
        (fun record => record.2.2) tag =
      State.mapHistory (state.selectClassical (fun entry => entry.1.read parameter)
        (rawValue (wordEquiv width label) (ProductTag.trailingPath parameter tag)))
        (fun record => (record.1, (record.2, tag))) := by
  unfold WordTree.labelFiber State.selectHistory
  rw [ProductTag.trailing_execute, ExecutionState.mapClassical_selectClassical,
    ExecutionState.mapClassical_selectClassical]
  apply ExecutionState.ext
  intro result
  apply DensityOperator.ext
  simp only [State.mapHistory, ExecutionState.mapClassical_block_matrix]
  apply Finset.sum_congr rfl
  intro entry _
  have members := raw_fiber parameter entry.1 label tag
  by_cases hit : entry.1.read parameter =
      rawValue (wordEquiv width label) (ProductTag.trailingPath parameter tag)
  · have exactRead := members.mpr hit
    simp [ExecutionState.selectClassical_block, Function.comp_def, hit, exactRead.1, exactRead.2]
  · by_cases first : WordTree.readLabel width (firstInput parameter) entry.1 = label
    · have tail : ProductTag.trailingRecord parameter entry.1 ≠ tag :=
        fun equal => hit (members.mp ⟨first, equal⟩)
      simp [ExecutionState.selectClassical_block, Function.comp_def, hit, tail]
    · simp [ExecutionState.selectClassical_block, Function.comp_def, hit, first,
        DensityOperator.zero_matrix]

/-- The complete raw value chooses exactly its original input fiber and original child path. -/
lemma execute_block (parameter : CInputRef pre (Parameter width))
    (arms : Fin (2 ^ width) → Circuit model pre post allowAllocation)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State pre Reference (model.HiddenState × History))
    (store : Store post) (hidden : model.HiddenState) (history : History)
    (path : (code parameter arms).Path) :
    let raw := paths parameter arms path
    ((code parameter arms).execute environment Reference state).block
        (store, (hidden, (history, path))) =
      ((arms (ProductTag.wordIndex raw.1.first)).execute environment Reference
        (state.selectClassical (fun entry => entry.1.read parameter) raw.1)).block
          (store, (hidden, (history, raw.2))) := by
  dsimp only
  rw [decoded_path]
  let tagCode : Circuit model pre pre allowAllocation := tags parameter
  let tree : Circuit model pre post allowAllocation := firstCode parameter arms
  let prepared := tagCode.execute environment Reference state
  let chosen := WordTree.paths width (firstInput parameter) (fromLabels arms) path.2
  let arm : Circuit model pre post allowAllocation := arms (wordEquiv width chosen.1)
  let filtered := WordTree.labelFiber width (firstInput parameter) prepared chosen.1
  have encode : (WordTree.paths width (firstInput parameter) (fromLabels arms)).symm chosen =
      path.2 := Equiv.symm_apply_apply _ _
  let reassociate := (Equiv.refl model.HiddenState).prodCongr
    (Equiv.prodAssoc History tagCode.Path tree.Path)
  apply DensityOperator.ext
  change (((tagCode.seq tree).execute environment Reference state).block
    (store, (hidden, (history, (path.1, path.2))))).matrix = _
  rw [Circuit.execute_seq]
  refine (WordTree.mapHistory_block_matrix (tree.execute environment Reference prepared)
    reassociate reassociate.injective store (hidden, ((history, path.1), path.2))).trans ?_
  have branch := WordTree.execute_block width environment store hidden (history, path.1)
    (firstInput parameter) (fromLabels arms) prepared chosen.1 chosen.2
  rw [show (⟨chosen.1, chosen.2⟩ : Σ label : WordTree.Label width,
    (fromLabels arms label).Path) = chosen from rfl, encode] at branch
  refine (congrArg DensityOperator.matrix branch).trans ?_
  have outputTag : ((arm.execute environment Reference filtered).selectHistory
      (fun record => record.2.1.2) path.1).block (store, (hidden, ((history, path.1), chosen.2))) =
      (arm.execute environment Reference filtered).block
        (store, (hidden, ((history, path.1), chosen.2))) := by
    unfold State.selectHistory
    rw [ExecutionState.selectClassical_block]
    exact ite_eq_left rfl
  let fixed : State pre Reference (model.HiddenState × History) :=
    state.selectClassical (fun entry => entry.1.read parameter)
    (rawValue (wordEquiv width chosen.1) (ProductTag.trailingPath parameter path.1))
  have exactInput : filtered.selectHistory (fun record => record.2.2) path.1 =
      State.mapHistory fixed (fun record => (record.1, (record.2, path.1))) :=
    select_exact_raw parameter environment Reference state chosen.1 path.1
  rw [Circuit.execute_selectHistory arm environment Reference filtered
      (fun record : History × tagCode.Path => record.2) path.1,
    exactInput] at outputTag
  let tagPath : tagCode.Path := path.1
  let extendHistory (prior : History) : History × tagCode.Path := (prior, tagPath)
  let blockAtTag (result : State post Reference
      (model.HiddenState × ((History × tagCode.Path) × arm.Path))) :=
    result.block (store, (hidden, ((history, tagPath), chosen.2)))
  have movedTag := congrArg blockAtTag
    (Circuit.execute_mapHistory arm environment Reference fixed extendHistory)
  refine (congrArg DensityOperator.matrix (outputTag.symm.trans movedTag)).trans ?_
  let attach (record : model.HiddenState × (History × arm.Path)) :=
    (record.1, ((record.2.1, tagPath), record.2.2))
  have injective : Function.Injective attach := by
    rintro ⟨hiddenLeft, historyLeft, pathLeft⟩ ⟨hiddenRight, historyRight, pathRight⟩ equal
    simpa [attach] using equal
  exact WordTree.mapHistory_block_matrix (arm.execute environment Reference fixed)
    attach injective store (hidden, (history, chosen.2))

end

end QuantumAlg.Circuit.ProductFieldCases
