/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.StoredOrder.Semantics
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Shared.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Exposure.Resources

/-!
# Stored checked-inverse and selected-exposure resources

The actual copied modulus enters the unchanged checked arithmetic, followed
by the real fixed-bit selected exposure and three caller copies. Both checked
output cells remain live through these successive arithmetic scopes.
-/

namespace QuantumAlg.ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Nearest.Shared

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular RawRecovery.Native

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- The paid stored-modulus checked inverse and all possible exposure events. -/
def checkedExposureEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : ResourcePool model :=
  NumberTheory.Checked.Native.Shared.checkedInverseEnvelope model width +
    ResourcePool.ofList (selectedExposureEvents model width true)

/-- Checked inversion is serially followed by the selected exposure. -/
def checkedExposureDepthLimit (width : Nat)
    (duration : Resource.Event model → Nat) : Nat :=
  NumberTheory.Checked.Native.Shared.checkedInverseDepthLimit width duration +
    selectedExposureDepthLimit width duration

private lemma checkedExposureBody_pool_le
    (left negatedRight : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit)
    (path : (storedCheckedExposureBody (model := model) left negatedRight modulus success inverse
      inverseSuccess candidate reconstruction).Path) :
    (storedCheckedExposureBody (model := model) left negatedRight modulus success inverse
      inverseSuccess candidate reconstruction).resourcePool path ≤
      checkedExposureEnvelope model width := by
  change ResourcePool.ofList
    ((NumberTheory.Checked.Native.Shared.withCheckedInverse (model := model)
      left modulus success inverse).eventTrace path.1 ++
    (withSelectedExposure (model := model) (.product left (.product negatedRight (scaleRead
      inverse))) modulus
      (scaleRead success) inverseSuccess candidate reconstruction).eventTrace path.2) ≤ _
  rw [ResourcePool.ofList_append]
  exact add_le_add
    (NumberTheory.Checked.Native.Shared.withCheckedInverse_pool_le
      modulus left success inverse path.1)
    (selectedExposure_pool_le _ _ _ _ _ _ path.2)

/-- Both actual checked result cells remain live through the complete pool exposure bound. -/
lemma withCheckedExposure_pool_le
    (refs : PreparationRefs ctx width)
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit)
    (path : (withStoredCheckedExposure (model := model) refs inverseSuccess candidate
      reconstruction).Path) :
    (withStoredCheckedExposure (model := model) refs inverseSuccess candidate
      reconstruction).resourcePool path ≤
      checkedExposureEnvelope model width := by
  exact withCellsFrom_pool_le (Transport.id ctx) (checkedResultShapes width)
    (fun cells _ transport _ => storedCheckedExposureBody (model := model)
      (transport.liftInput (scaleRead refs.left))
      (transport.liftInput (scaleRead refs.negatedRight))
      (transport.liftInput (scaleRead refs.modulusWide))
      (checkedSuccessCell cells) (checkedInverseCell cells)
      (transport.liftWrite inverseSuccess) (transport.liftWrite candidate)
      (transport.liftWrite reconstruction))
    (checkedExposureEnvelope model width)
    (fun cells _ transport _ selected =>
      checkedExposureBody_pool_le _ _ _ _ _ _ _ _ selected) path

private lemma checkedExposureBody_depth_le
    (left negatedRight : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit) (duration : Resource.Event model → Nat)
    (path : (storedCheckedExposureBody (model := model) left negatedRight modulus success inverse
      inverseSuccess candidate reconstruction).Path) :
    (storedCheckedExposureBody (model := model) left negatedRight modulus success inverse
      inverseSuccess candidate reconstruction).depth duration path ≤
      checkedExposureDepthLimit width duration := by
  exact Nat.add_le_add
    (NumberTheory.Checked.Native.Shared.withCheckedInverse_depth_le
      modulus left success inverse duration path.1)
    (selectedExposure_depth_le _ _ _ _ _ _ duration path.2)

/-- Both actual checked result cells remain live through the complete depth exposure bound. -/
lemma withCheckedExposure_depth_le
    (refs : PreparationRefs ctx width)
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit) (duration : Resource.Event model → Nat)
    (path : (withStoredCheckedExposure (model := model) refs inverseSuccess candidate
      reconstruction).Path) :
    (withStoredCheckedExposure (model := model) refs inverseSuccess candidate reconstruction).depth
      duration path ≤
      checkedExposureDepthLimit width duration := by
  exact withCellsFrom_depth_le (Transport.id ctx) (checkedResultShapes width)
    (fun cells _ transport _ => storedCheckedExposureBody (model := model)
      (transport.liftInput (scaleRead refs.left))
      (transport.liftInput (scaleRead refs.negatedRight))
      (transport.liftInput (scaleRead refs.modulusWide))
      (checkedSuccessCell cells) (checkedInverseCell cells)
      (transport.liftWrite inverseSuccess) (transport.liftWrite candidate)
      (transport.liftWrite reconstruction))
    duration (checkedExposureDepthLimit width duration)
    (fun cells _ transport _ selected =>
      checkedExposureBody_depth_le _ _ _ _ _ _ _ _ duration selected) path

private lemma checkedExposureBody_resident_le
    (left negatedRight : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit)
    (path : (storedCheckedExposureBody (model := model) left negatedRight modulus success inverse
      inverseSuccess candidate reconstruction).Path) :
    (storedCheckedExposureBody (model := model) left negatedRight modulus success inverse
      inverseSuccess candidate reconstruction).peakResidentSpace path ≤
      checkedRecoveryActiveSpace model.kind width + ctx.residentSpace := by
  refine (Circuit.peakResidentSpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · exact (NumberTheory.Checked.Native.Shared.withCheckedInverse_resident_le
      modulus left success inverse path.1).trans
      (add_le_add (SpacePool.le_max_left _ _) le_rfl)
  · exact (withSelectedExposure_resident_le _ _ _ _ _ _ path.2).trans
      (add_le_add (SpacePool.le_max_right _ _) le_rfl)

/-- Both actual checked result cells remain live through the complete resident exposure bound. -/
lemma withCheckedExposure_resident_le
    (refs : PreparationRefs ctx width)
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit)
    (path : (withStoredCheckedExposure (model := model) refs inverseSuccess candidate
      reconstruction).Path) :
    (withStoredCheckedExposure (model := model) refs inverseSuccess candidate
      reconstruction).peakResidentSpace path ≤
      ((checkedResultShapes width).map SpacePool.ofShape).sum +
        checkedRecoveryActiveSpace model.kind width + ctx.residentSpace := by
  exact withCellsFrom_resident_le (Transport.id ctx) (checkedResultShapes width)
    (fun cells _ transport _ => storedCheckedExposureBody (model := model)
      (transport.liftInput (scaleRead refs.left))
      (transport.liftInput (scaleRead refs.negatedRight))
      (transport.liftInput (scaleRead refs.modulusWide))
      (checkedSuccessCell cells) (checkedInverseCell cells)
      (transport.liftWrite inverseSuccess) (transport.liftWrite candidate)
      (transport.liftWrite reconstruction))
    (checkedRecoveryActiveSpace model.kind width)
    (fun cells _ transport _ selected =>
      checkedExposureBody_resident_le _ _ _ _ _ _ _ _ selected) path

private lemma checkedExposureBody_auxiliary_le
    (left negatedRight : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit)
    (path : (storedCheckedExposureBody (model := model) left negatedRight modulus success inverse
      inverseSuccess candidate reconstruction).Path) :
    (storedCheckedExposureBody (model := model) left negatedRight modulus success inverse
      inverseSuccess candidate reconstruction).peakAuxiliarySpace path ≤
      checkedRecoveryActiveSpace model.kind width + ctx.auxiliarySpace := by
  refine (Circuit.peakAuxiliarySpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · exact (NumberTheory.Checked.Native.Shared.withCheckedInverse_auxiliary_le
      modulus left success inverse path.1).trans
      (add_le_add (SpacePool.le_max_left _ _) le_rfl)
  · exact (withSelectedExposure_auxiliary_le _ _ _ _ _ _ path.2).trans
      (add_le_add (SpacePool.le_max_right _ _) le_rfl)

/-- Both actual checked result cells remain live through the complete auxiliary exposure bound. -/
lemma withCheckedExposure_auxiliary_le
    (refs : PreparationRefs ctx width)
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit)
    (path : (withStoredCheckedExposure (model := model) refs inverseSuccess candidate
      reconstruction).Path) :
    (withStoredCheckedExposure (model := model) refs inverseSuccess candidate
      reconstruction).peakAuxiliarySpace
      path ≤
      ((checkedResultShapes width).map SpacePool.ofShape).sum +
        checkedRecoveryActiveSpace model.kind width + ctx.auxiliarySpace := by
  exact withCellsFrom_auxiliary_le (Transport.id ctx) (checkedResultShapes width)
    (fun cells _ transport _ => storedCheckedExposureBody (model := model)
      (transport.liftInput (scaleRead refs.left))
      (transport.liftInput (scaleRead refs.negatedRight))
      (transport.liftInput (scaleRead refs.modulusWide))
      (checkedSuccessCell cells) (checkedInverseCell cells)
      (transport.liftWrite inverseSuccess) (transport.liftWrite candidate)
      (transport.liftWrite reconstruction))
    (checkedRecoveryActiveSpace model.kind width)
    (fun cells _ transport _ selected =>
      checkedExposureBody_auxiliary_le _ _ _ _ _ _ _ _ selected) path

end

end QuantumAlg.ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Nearest.Shared
