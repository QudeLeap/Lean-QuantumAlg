/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Exposure.Coordinates
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Exposure.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.StoredOrder.Exposure
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Shared.Resources
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Induction

/-! # Native event coordinates of the actual stored-order checked exposure -/

namespace QuantumAlg.ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Nearest

open Execution ClassicalWorkspace RawRecovery.Native
open QuantumAlg.ClassicalRoutines.NumberTheory.Checked.Native

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat} (event : Resource.Event model)
  (outside : ∀ coordinate, event ≠ .classicalOperation coordinate)

include outside in
private lemma retainedCheckedInverse_envelope_count_zero :
    ResourcePool.count event (Shared.checkedInverseEnvelope model width) = 0 := by
  simp only [Shared.checkedInverseEnvelope, checkedSelectionEnvelope,
    ResourcePool.count_add, ResourcePool.count_max, xgcd_count_zero event outside,
    signedReduction_count_zero event outside]
  simp [checkedDecisionEvents, ResourcePool.ofList, ResourcePool.count, outside]

include outside in
private lemma selectedExposure_envelope_count_zero :
    ResourcePool.count event (ResourcePool.ofList (selectedExposureEvents model width true)) =
      0 := by
  simp [selectedExposureEvents, exposureCopyEvents, NormalizedRecovery.Native.recoveryEvents,
    ResourcePool.ofList, ResourcePool.count, outside]

include outside in
private lemma storedCheckedExposureBody_nonclassical_count_zero
    (left negatedRight : CInputRef ctx (.unsignedWord width))
    (order : CInputRef ctx (.unsignedWord (width + 1)))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit)
    (path : (storedCheckedExposureBody (model := model) left negatedRight order success inverse
      inverseSuccess candidate reconstruction).Path) :
    ResourcePool.count event ((storedCheckedExposureBody (model := model) left negatedRight order
      success inverse inverseSuccess candidate reconstruction).resourcePool path) = 0 := by
  let checked := Shared.withCheckedInverse (model := model) left order success inverse
  let exposureInput := CInputRef.product left (.product negatedRight (scaleRead inverse))
  let ready := scaleRead success
  let expose := withSelectedExposure (model := model) exposureInput order ready
    inverseSuccess candidate reconstruction
  have inversion : ResourcePool.count event (checked.resourcePool path.1) = 0 :=
    Nat.eq_zero_of_le_zero (((ResourcePool.le_iff_count.mp
      (Shared.withCheckedInverse_pool_le order left success inverse path.1)) event).trans_eq
        (retainedCheckedInverse_envelope_count_zero (width := width) event outside))
  have selected : ResourcePool.count event (expose.resourcePool path.2) = 0 :=
    Nat.eq_zero_of_le_zero (((ResourcePool.le_iff_count.mp
      (selectedExposure_pool_le exposureInput order ready inverseSuccess candidate reconstruction
        path.2)) event).trans_eq
        (selectedExposure_envelope_count_zero (width := width) event outside))
  exact (Circuit.resourcePool_count_seq checked expose event path).trans
    (congrArg₂ Nat.add inversion selected)

include outside in
/-- The stored checked inverse and its actual exposure writes emit only classical events. -/
lemma withStoredCheckedExposure_nonclassical_count_zero
    (refs : PreparationRefs ctx width)
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit) :
    let code := withStoredCheckedExposure (model := model) refs inverseSuccess candidate
      reconstruction
    ∀ path : code.Path, ResourcePool.count event (code.resourcePool path) = 0 := by
  intro code path
  change ResourcePool.count event ((withStoredCheckedExposure (model := model) refs
    inverseSuccess candidate reconstruction).resourcePool path) = 0
  unfold withStoredCheckedExposure
  exact withCellsFrom_property (Transport.id ctx) (checkedResultShapes width)
    (fun cells _ transport _ => storedCheckedExposureBody (model := model)
      (transport.liftInput (scaleRead refs.left))
      (transport.liftInput (scaleRead refs.negatedRight))
      (transport.liftInput (scaleRead refs.modulusWide)) (checkedSuccessCell cells)
      (checkedInverseCell cells) (transport.liftWrite inverseSuccess)
      (transport.liftWrite candidate) (transport.liftWrite reconstruction))
    (fun _ body => ∀ child : body.Path, ResourcePool.count event (body.resourcePool child) = 0)
    (fun _ _ _ _ _ lower child => lower child)
    (fun _ _ _ _ child => storedCheckedExposureBody_nonclassical_count_zero event
      outside _ _ _ _ _ _ _ _ child) path

end

end QuantumAlg.ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Nearest
