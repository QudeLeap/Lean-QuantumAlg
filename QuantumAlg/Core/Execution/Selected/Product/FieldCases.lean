/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Selected.Product.Tag
import all QuantumAlg.Core.Execution.Selected.WordTree
import all QuantumAlg.Core.Execution.Trace
import Lean.Elab.Tactic.Omega

/-! # Stored first-word arms with the original complete raw product record -/

namespace QuantumAlg.Circuit.ProductFieldCases

open Execution ProductTag

noncomputable section

variable {model : ExecutionModel} {pre post : RuntimeCtx model.kind} {allowAllocation : Bool}
  {width : Nat}

def firstInput (parameter : CInputRef pre (Parameter width)) (index : Fin width) :
    CInputRef pre .bit :=
  .wordBitGet (.first parameter) index

def wordEquiv (width : Nat) : WordTree.Label width ≃ Fin (2 ^ width) :=
  (WordTree.labelEquiv width).trans (ProductTag.boolWord width)

lemma first_read (parameter : CInputRef pre (Parameter width)) (store : Store pre) :
    wordEquiv width (WordTree.readLabel width (firstInput parameter) store) =
      ProductTag.wordIndex (store.read parameter).first := by
  exact (congrArg (ProductTag.boolWord width)
    (WordTree.labelEquiv_read width (firstInput parameter) store)).trans
      (ProductTag.boolWord_read (.first parameter) store)

private def fromLabels (arms : Fin (2 ^ width) → Circuit model pre post allowAllocation)
    (label : WordTree.Label width) : Circuit model pre post allowAllocation :=
  arms (wordEquiv width label)

def firstCode (parameter : CInputRef pre (Parameter width))
    (arms : Fin (2 ^ width) → Circuit model pre post allowAllocation) :
    Circuit model pre post allowAllocation :=
  WordTree.code width (firstInput parameter) (fromLabels arms)

/-- Record the actual flag and last word before the concrete first-word child can write. -/
def code (parameter : CInputRef pre (Parameter width))
    (arms : Fin (2 ^ width) → Circuit model pre post allowAllocation) :
    Circuit model pre post allowAllocation :=
  (ProductTag.trailing parameter).seq (firstCode parameter arms)

def firstPaths (parameter : CInputRef pre (Parameter width))
    (arms : Fin (2 ^ width) → Circuit model pre post allowAllocation) :
    (firstCode parameter arms).Path ≃ (Σ index : Fin (2 ^ width), (arms index).Path) :=
  (WordTree.paths width (firstInput parameter) (fromLabels arms)).trans
    (Equiv.sigmaCongrLeft (β := fun index => (arms index).Path) (wordEquiv width))

/-- Every stored path decodes to the complete raw tuple and the same dependent child path. -/
def paths (parameter : CInputRef pre (Parameter width))
    (arms : Fin (2 ^ width) → Circuit model pre post allowAllocation) :
    (code parameter arms).Path ≃
      (Σ raw : (Parameter width).Value, (arms (ProductTag.wordIndex raw.first)).Path) :=
  ProductTag.parameterPath parameter (firstCode parameter arms) (fun index => (arms index).Path)
    (firstPaths parameter arms)

private lemma decoded_path (parameter : CInputRef pre (Parameter width))
    (arms : Fin (2 ^ width) → Circuit model pre post allowAllocation)
    (path : (code parameter arms).Path) :
    let selected := WordTree.paths width (firstInput parameter) (fromLabels arms) path.2
    let tag := ProductTag.trailingPath parameter path.1
    paths parameter arms path =
      ⟨.product (.unsignedWord (wordEquiv width selected.1))
          (.product (.bit tag.1) (.unsignedWord tag.2)), selected.2⟩ := by
  let selected := WordTree.paths width (firstInput parameter) (fromLabels arms) path.2
  change (ProductTag.productPath (fun index => (arms index).Path))
        (ProductTag.trailingPath parameter path.1, ⟨wordEquiv width selected.1, selected.2⟩) = _
  generalize ProductTag.trailingPath parameter path.1 = tag
  rcases tag with ⟨flag, last⟩
  rfl

/-- The literal budget counts every stored tag, comparison and original child. -/
lemma code_size (parameter : CInputRef pre (Parameter width))
    (arms : Fin (2 ^ width) → Circuit model pre post allowAllocation) :
    (code parameter arms).size =
      2 ^ width + 1 + 4 * (width + 1) + WordTree.armSize width (fromLabels arms) := by
  change 1 + (ProductTag.trailing (model := model) (allowAllocation := allowAllocation)
      parameter).size + (WordTree.code width (firstInput parameter) (fromLabels arms)).size = _
  rw [ProductTag.trailing_size, WordTree.code_size]
  have positive : 0 < (2 : Nat) ^ width := pow_pos (by decide) _
  omega

/-- Events, native multiplicities, duration and both peaks agree with the selected original arm. -/
lemma path_accounting (parameter : CInputRef pre (Parameter width))
    (arms : Fin (2 ^ width) → Circuit model pre post allowAllocation)
    (duration : Resource.Event model → Nat) (path : (code parameter arms).Path) :
    let raw := paths parameter arms path
    let arm := arms (ProductTag.wordIndex raw.1.first)
    (code parameter arms).eventTrace path = arm.eventTrace raw.2 ∧
      (code parameter arms).resourcePool path = arm.resourcePool raw.2 ∧
      (code parameter arms).depth duration path = arm.depth duration raw.2 ∧
      (code parameter arms).peakResidentSpace path = arm.peakResidentSpace raw.2 ∧
      (code parameter arms).peakAuxiliarySpace path = arm.peakAuxiliarySpace raw.2 := by
  dsimp only
  rw [decoded_path]
  let selected := WordTree.paths width (firstInput parameter) (fromLabels arms) path.2
  let child : Circuit model pre post allowAllocation := arms (wordEquiv width selected.1)
  have chosen := WordTree.path_accounting width (firstInput parameter) (fromLabels arms) path.2
  have events :
      (firstCode parameter arms).eventTrace path.2 = child.eventTrace selected.2 :=
    chosen.1
  have contexts :
      (firstCode parameter arms).visitedContexts path.2 = child.visitedContexts selected.2 :=
    chosen.2.1
  have depth :
      (firstCode parameter arms).eventDepth path.2 = child.eventDepth selected.2 :=
    chosen.2.2
  refine ⟨(ProductTag.trailing_seq_eventTrace parameter _ path).trans events, ?_, ?_, ?_, ?_⟩
  · refine (ProductTag.trailing_seq_resourcePool parameter _ path).trans ?_
    exact congrArg ResourcePool.ofList events
  · refine (ProductTag.trailing_seq_depth parameter _ duration path).trans ?_
    exact congrArg (DepthExpr.depthEval duration) depth
  · refine (ProductTag.trailing_seq_resident parameter _ path).trans ?_
    exact congrArg (Circuit.peak RuntimeCtx.residentSpace) contexts
  · refine (ProductTag.trailing_seq_auxiliary parameter _ path).trans ?_
    exact congrArg (Circuit.peak RuntimeCtx.auxiliarySpace) contexts

end

end QuantumAlg.Circuit.ProductFieldCases
