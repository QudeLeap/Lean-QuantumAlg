/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Selection
import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.Bounds

/-!
# Actual gcd decision and selected signed-reduction resources

The original increment and equality always execute. Signed arithmetic runs
only on the actual successful branch. Its independent syntax envelope is
retained, while each selected path has exactly its own serial event duration.
The comparison-one scope is released before any signed workspace is allocated.
-/

namespace QuantumAlg.ClassicalRoutines.NumberTheory.Checked.Native

open Execution SignedReduction SignedReduction.Native

noncomputable section

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}

/-- Original widened-one increment and stored gcd comparison, in their actual order. -/
def checkedDecisionEvents (model : ExecutionModel) [BitWord.Selected model] (width : Nat) : List
  (Resource.Event model) :=
  [.classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordUnary .increment (width + 1))),
    .classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordBinary .equal (width + 1)))]

/-- Original syntax allowance includes signed reduction on the successful branch only. -/
def checkedSelectionEnvelope (model : ExecutionModel) [BitWord.Selected model] (width : Nat) :
  ResourcePool model :=
  ResourcePool.ofList (checkedDecisionEvents model width) +
    ResourcePool.max (signedReductionEnvelope model width) 0

/-- Original serial decision duration followed by the selected signed-arithmetic allowance. -/
def checkedSelectionDepthLimit {model : ExecutionModel} [BitWord.Selected model] (width : Nat)
  (duration : Resource.Event model → Nat) : Nat :=
  ((checkedDecisionEvents model width).map duration).sum + signedReductionDepthLimit width duration

/-- The original decision-one and signed scopes have successive, nonoverlapping lifetimes. -/
def checkedSelectionSpaceLimit (kind : ProblemKind) (width : Nat) : SpacePool kind :=
  SpacePool.max (SpacePool.ofShape (.unsignedWord (width + 1)))
    (signedReductionSpaceLimit kind width)

private lemma checked_choice_pool_le {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind}
    (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (inverse : CWriteRef ctx (.unsignedWord width)) (success : CWriteRef ctx .bit)
    (path : (Circuit.ifBit (decisionRead success)
      (withSignedReduction (model := model) raw modulus inverse) (.id ctx)).Path) :
    (Circuit.ifBit (decisionRead success)
      (withSignedReduction (model := model) raw modulus inverse) (.id ctx)).resourcePool path ≤
      ResourcePool.max (signedReductionEnvelope model width) 0 := by
  cases path with
  | inl path =>
      exact (withSignedReduction_pool_le raw modulus inverse path).trans
        (ResourcePool.le_max_left _ _)
  | inr path => exact ResourcePool.le_max_right _ _

/-- The real stored-status branch satisfies the original independent syntax allowance. -/
lemma checkedCoefficientSelection_pool_le {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind}
    (gcd : CInputRef ctx (.unsignedWord (width + 1)))
    (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (path : (checkedCoefficientSelection (model := model) gcd raw modulus success inverse).Path) :
    (checkedCoefficientSelection (model := model) gcd raw modulus success inverse).resourcePool
      path ≤
      checkedSelectionEnvelope model width := by
  change ResourcePool.ofList ((withUnitDecision (model := model) gcd success).eventTrace path.1 ++
    (Circuit.ifBit (decisionRead success)
      (withSignedReduction (model := model) raw modulus inverse) (.id ctx)).eventTrace path.2)
      ≤ _
  rw [withUnitDecision_eventTrace, ResourcePool.ofList_append]
  exact add_le_add le_rfl (checked_choice_pool_le raw modulus inverse success path.2)

private lemma checked_choice_duration_trace {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind}
    (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (inverse : CWriteRef ctx (.unsignedWord width)) (success : CWriteRef ctx .bit)
    (duration : Resource.Event model → Nat)
    (path : (Circuit.ifBit (decisionRead success)
      (withSignedReduction (model := model) raw modulus inverse) (.id ctx)).Path) :
    (Circuit.ifBit (decisionRead success)
      (withSignedReduction (model := model) raw modulus inverse) (.id ctx)).depth duration path =
      (((Circuit.ifBit (decisionRead success)
      (withSignedReduction (model := model) raw modulus inverse) (.id ctx)).eventTrace path).map
        duration).sum := by
  cases path with
  | inl path =>
      exact (withSignedReduction_durationDepth raw modulus inverse duration path).trans
        (congrArg (fun events => (events.map duration).sum)
          (withSignedReduction_eventTrace raw modulus inverse path)).symm
  | inr path => rfl

/-- Every actual selected branch has exactly the serial duration of its own emitted events. -/
lemma checkedCoefficientSelection_duration_eventTrace {model : ExecutionModel}
  [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind}
    (gcd : CInputRef ctx (.unsignedWord (width + 1)))
    (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (duration : Resource.Event model → Nat)
    (path : (checkedCoefficientSelection (model := model) gcd raw modulus success inverse).Path) :
    (checkedCoefficientSelection (model := model) gcd raw modulus success inverse).depth duration
      path =
      (((checkedCoefficientSelection (model := model) gcd raw modulus success inverse).eventTrace
        path).map
        duration).sum := by
  have selected := checked_choice_duration_trace raw modulus inverse success duration path.2
  change (withUnitDecision (model := model) gcd success).depth duration path.1 +
    (Circuit.ifBit (decisionRead success)
      (withSignedReduction (model := model) raw modulus inverse) (.id ctx)).depth duration
      path.2 =
      (((withUnitDecision (model := model) gcd success).eventTrace path.1 ++
        (Circuit.ifBit (decisionRead success)
      (withSignedReduction (model := model) raw modulus inverse) (.id ctx)).eventTrace
          path.2).map
          duration).sum
  rw [withUnitDecision_durationDepth, withUnitDecision_eventTrace, selected]
  simp only [List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

/-- The actual decision and selected reduction satisfy the original serial duration allowance. -/
lemma checkedCoefficientSelection_depth_le {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind}
    (gcd : CInputRef ctx (.unsignedWord (width + 1)))
    (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (duration : Resource.Event model → Nat)
    (path : (checkedCoefficientSelection (model := model) gcd raw modulus success inverse).Path) :
    (checkedCoefficientSelection (model := model) gcd raw modulus success inverse).depth duration
      path ≤
      checkedSelectionDepthLimit width duration := by
  have selected : (Circuit.ifBit (decisionRead success)
      (withSignedReduction (model := model) raw modulus inverse) (.id ctx)).depth
      duration path.2 ≤ signedReductionDepthLimit width duration := by
    cases path.2 with
    | inl branch => exact withSignedReduction_depth_le raw modulus inverse duration branch
    | inr branch => exact Nat.zero_le _
  change (withUnitDecision (model := model) gcd success).depth duration path.1 +
    (Circuit.ifBit (decisionRead success)
      (withSignedReduction (model := model) raw modulus inverse) (.id ctx)).depth
      duration path.2 ≤ checkedSelectionDepthLimit width duration
  rw [withUnitDecision_durationDepth]
  simpa only [checkedSelectionDepthLimit, checkedDecisionEvents, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc] using
      Nat.add_le_add_left selected
        (((checkedDecisionEvents model width).map duration).sum)

private lemma checked_choice_resident_le {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind}
    (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (inverse : CWriteRef ctx (.unsignedWord width)) (success : CWriteRef ctx .bit)
    (path : (Circuit.ifBit (decisionRead success)
      (withSignedReduction (model := model) raw modulus inverse) (.id ctx)).Path) :
    (Circuit.ifBit (decisionRead success)
      (withSignedReduction (model := model) raw modulus inverse) (.id ctx)).peakResidentSpace path ≤
      checkedSelectionSpaceLimit model.kind width + ctx.residentSpace := by
  cases path with
  | inl path =>
      exact (withSignedReduction_resident_le raw modulus inverse path).trans
        (add_le_add (SpacePool.le_max_right _ _) le_rfl)
  | inr path =>
      change SpacePool.max ctx.residentSpace 0 ≤ _
      rw [SpacePool.max_zero]
      exact le_add_self

/-- The real decision-one scope is released before the signed resident workspace is allocated. -/
lemma checkedCoefficientSelection_resident_le {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind}
    (gcd : CInputRef ctx (.unsignedWord (width + 1)))
    (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (path : (checkedCoefficientSelection (model := model) gcd raw modulus success inverse).Path) :
    (checkedCoefficientSelection (model := model) gcd raw modulus success
      inverse).peakResidentSpace path ≤
      checkedSelectionSpaceLimit model.kind width + ctx.residentSpace := by
  refine (le_of_eq (Circuit.peakResidentSpace_seq (withUnitDecision (model := model) gcd success)
    (Circuit.ifBit (decisionRead success)
      (withSignedReduction (model := model) raw modulus inverse) (.id ctx)) path)).trans ?_
  apply SpacePool.max_le
  · exact (le_of_eq (withUnitDecision_resident gcd success path.1)).trans
      (add_le_add (SpacePool.le_max_left _ _) le_rfl)
  · exact checked_choice_resident_le raw modulus inverse success path.2

private lemma checked_choice_auxiliary_le {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind}
    (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (inverse : CWriteRef ctx (.unsignedWord width)) (success : CWriteRef ctx .bit)
    (path : (Circuit.ifBit (decisionRead success)
      (withSignedReduction (model := model) raw modulus inverse) (.id ctx)).Path) :
    (Circuit.ifBit (decisionRead success)
      (withSignedReduction (model := model) raw modulus inverse) (.id ctx)).peakAuxiliarySpace
      path ≤
      checkedSelectionSpaceLimit model.kind width + ctx.auxiliarySpace := by
  cases path with
  | inl path =>
      exact (withSignedReduction_auxiliary_le raw modulus inverse path).trans
        (add_le_add (SpacePool.le_max_right _ _) le_rfl)
  | inr path =>
      change SpacePool.max ctx.auxiliarySpace 0 ≤ _
      rw [SpacePool.max_zero]
      exact le_add_self

/-- The corresponding auxiliary bound counts both real sequential workspace lifetimes. -/
lemma checkedCoefficientSelection_auxiliary_le {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind}
    (gcd : CInputRef ctx (.unsignedWord (width + 1)))
    (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (path : (checkedCoefficientSelection (model := model) gcd raw modulus success inverse).Path) :
    (checkedCoefficientSelection (model := model) gcd raw modulus success
      inverse).peakAuxiliarySpace path ≤
      checkedSelectionSpaceLimit model.kind width + ctx.auxiliarySpace := by
  refine (le_of_eq (Circuit.peakAuxiliarySpace_seq (withUnitDecision (model := model) gcd success)
    (Circuit.ifBit (decisionRead success)
      (withSignedReduction (model := model) raw modulus inverse) (.id ctx)) path)).trans ?_
  apply SpacePool.max_le
  · exact (le_of_eq (withUnitDecision_auxiliary gcd success path.1)).trans
      (add_le_add (SpacePool.le_max_left _ _) le_rfl)
  · exact checked_choice_auxiliary_le raw modulus inverse success path.2

end

end QuantumAlg.ClassicalRoutines.NumberTheory.Checked.Native
