/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native
import all QuantumAlg.Core.Execution.Trace

/-!
# Actual resource-path selection by complete addition dispatch

The original five stored predicates select one actual arm. Its native events,
dependency expression and complete visited contexts are exactly those of the
same actual dispatch path; branching introduces no detached accounting model.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native

open Execution

variable {model : ExecutionModel} {environment : model.Environment} {ctx : RuntimeCtx
  model.kind} {width : Nat}

/-- Each real dispatch path retains one real arm's events, dependencies and visited contexts. -/
lemma dispatch_selectedTrace (classifier : Classifier ctx width)
    (arms : Case → Circuit model ctx ctx)
    (path : (dispatch (model := model) classifier arms).Path) :
    ∃ selected, ∃ armPath : (arms selected).Path,
      (dispatch (model := model) classifier arms).eventTrace path =
        (arms selected).eventTrace armPath ∧
      (dispatch (model := model) classifier arms).eventDepth path =
        (arms selected).eventDepth armPath ∧
      (dispatch (model := model) classifier arms).visitedContexts path =
        (arms selected).visitedContexts armPath := by
  cases path with
  | inl selectedPath => exact ⟨.leftInfinity, selectedPath, rfl, rfl, rfl⟩
  | inr remaining =>
      cases remaining with
      | inl selectedPath => exact ⟨.rightInfinity, selectedPath, rfl, rfl, rfl⟩
      | inr remaining =>
          cases remaining with
          | inr selectedPath => exact ⟨.generic, selectedPath, rfl, rfl, rfl⟩
          | inl remaining =>
              cases remaining with
              | inr selectedPath => exact ⟨.vertical, selectedPath, rfl, rfl, rfl⟩
              | inl remaining =>
                  cases remaining with
                  | inr selectedPath => exact ⟨.doubling, selectedPath, rfl, rfl, rfl⟩
                  | inl selectedPath => exact ⟨.vertical, selectedPath, rfl, rfl, rfl⟩

end QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native
