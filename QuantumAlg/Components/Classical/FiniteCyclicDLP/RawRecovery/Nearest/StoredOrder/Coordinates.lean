/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.StoredOrder.Exposure.Coordinates
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.StoredOrder.Preparation.Coordinates
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.StoredOrder.Semantics
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.StoredOrder.Preparation
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Induction

/-! # The actual stored-order finite-cyclic decoder's native coordinates -/

namespace QuantumAlg.ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Nearest

open Execution ClassicalWorkspace RawRecovery.Native

noncomputable section

/-- Preparation, checked exposure and their lexical cells add only classical events. -/
lemma stored_recovery_count_zero {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width orderWidth : Nat}
    (event : Resource.Event model) (outside : ∀ coordinate, event ≠ .classicalOperation coordinate)
    (order : CInputRef ctx (.unsignedWord orderWidth))
    (sample : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit)
    (path : (storedSingleIntoCells (model := model) order sample inverseSuccess candidate
      reconstruction).Path) :
    ResourcePool.count event ((storedSingleIntoCells (model := model) order sample
      inverseSuccess candidate reconstruction).resourcePool path) = 0 := by
  unfold storedSingleIntoCells withStoredPreparation
  refine withCellsFrom_property (Transport.id ctx) (preparationShapes width)
    (fun cells _ transport _ => .seq
      (storedPreparationBody (model := model) (transport.liftInput order)
        (transport.liftInput sample) (preparationRefs cells.tail) cells.head.ref)
      (withStoredCheckedExposure (model := model) (preparationRefs cells.tail)
        (transport.liftWrite inverseSuccess) (transport.liftWrite candidate)
        (transport.liftWrite reconstruction)))
    (fun _ body => ∀ child : body.Path, ResourcePool.count event (body.resourcePool child) = 0)
    (fun _ _ _ _ _ lower child => lower child) ?_ path
  intro inner cells _ transport _ child
  let refs := preparationRefs cells.tail
  let before := storedPreparationBody (model := model) (transport.liftInput order)
    (transport.liftInput sample) refs cells.head.ref
  let after := withStoredCheckedExposure (model := model) refs (transport.liftWrite inverseSuccess)
    (transport.liftWrite candidate) (transport.liftWrite reconstruction)
  exact (Circuit.resourcePool_count_seq before after event child).trans
    (congrArg₂ Nat.add
      (storedPreparationBody_nonclassical_count_zero event outside _ _ refs _ child.1)
      (withStoredCheckedExposure_nonclassical_count_zero event outside refs _ _ _ child.2))

end

end QuantumAlg.ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Nearest
