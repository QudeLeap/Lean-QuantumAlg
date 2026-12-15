/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Capacity.Mask
import all QuantumAlg.Components.Classical.BitWidth.Clog.Resources

/-! # Native-space-independent event ledger of the actual Shor capacity mask -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Capacity.Mask

open ClassicalRoutines

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat}

private def event (label : Resource.ClassicalOpLabel) : Resource.Event model :=
  .classicalOperation (BitWord.selectedCoordinate (execution := model) label)

private def initializedBudget (width : Nat) : ResourcePool model :=
  BitWidth.Clog.envelope model width + ResourcePool.ofList
    [event (.wordUnary .copy (width + 1)), event (.wordBinary .bitXor width)]

private def takenBudget (width : Nat) : ResourcePool model :=
  ResourcePool.ofList [event (.wordUnary .shiftLeft width), event (.wordUnary .increment width),
    event (.wordUnary .decrement (width + 1))]

private def roundBudget (width : Nat) : ResourcePool model :=
  ResourcePool.singleton (event (.wordBinary .lessThan (width + 1))) +
    takenBudget (model := model) width

/-- The independent native ledger covers logarithm, countdown setup and all fixed slots. -/
def eventBudget (width : Nat) : ResourcePool model :=
  initializedBudget (model := model) width +
    ResourcePool.scale width (roundBudget (model := model) width)

private lemma initialization_pool_le (refs : Refs ctx width)
    (path : (initialization (model := model) refs).Path) :
    (initialization (model := model) refs).resourcePool path ≤
      initializedBudget (model := model) width := by
  let count := BitWidth.Clog.circuit (model := model) width
    refs.modulus refs.counter refs.activeWidth refs.flag
  change ResourcePool.ofList (count.eventTrace path.1 ++
    ((BitWord.instruction (execution := model) (counterOp refs)).eventTrace path.2.1 ++
      (BitWord.instruction (execution := model) (clearOp refs)).eventTrace path.2.2)) ≤ _
  rw [BitWord.bitWord_instruction_eventTrace, BitWord.bitWord_instruction_eventTrace,
    ResourcePool.ofList_append]
  exact add_le_add (BitWidth.Clog.runtimeClog_circuit_pool_le width
    refs.modulus refs.counter refs.activeWidth refs.flag path.1) le_rfl

private lemma taken_pool_eq (refs : Refs ctx width) (path : (positiveArm (model := model)
    refs).Path) : (positiveArm (model := model) refs).resourcePool path =
      takenBudget (model := model) width := by
  change ResourcePool.ofList
    ((BitWord.instruction (execution := model) (shiftOp refs)).eventTrace path.1 ++
      ((BitWord.instruction (execution := model) (appendOp refs)).eventTrace path.2.1 ++
        (BitWord.instruction (execution := model) (decrementOp refs)).eventTrace path.2.2)) = _
  rw [BitWord.bitWord_instruction_eventTrace, BitWord.bitWord_instruction_eventTrace,
    BitWord.bitWord_instruction_eventTrace]
  rfl

private lemma round_pool_le (refs : Refs ctx width) (path : (round (model := model) refs).Path) :
    (round (model := model) refs).resourcePool path ≤ roundBudget (model := model) width := by
  rcases path with ⟨compared, active | _⟩
  · change ResourcePool.ofList ((BitWord.instruction (execution := model)
      (compareOp refs)).eventTrace compared ++
      (positiveArm (model := model) refs).eventTrace active) ≤ _
    rw [BitWord.bitWord_instruction_eventTrace, ResourcePool.ofList_append]
    exact add_le_add le_rfl (taken_pool_eq refs active).le
  · change ResourcePool.ofList ((BitWord.instruction (execution := model)
      (compareOp refs)).eventTrace compared ++ []) ≤ _
    rw [BitWord.bitWord_instruction_eventTrace, ResourcePool.ofList_append]
    exact add_le_add le_rfl zero_le

private lemma slots_pool_le (refs : Refs ctx width) (count : Nat) :
    ∀ path : (Circuit.iterate count (round (model := model) refs)).Path,
      (Circuit.iterate count (round (model := model) refs)).resourcePool path ≤
        ResourcePool.scale count (roundBudget (model := model) width) := by
  induction count with
  | zero => intro path; exact le_rfl
  | succ count induction =>
      intro path
      change ResourcePool.ofList ((List.ofFn (fun index : Fin (count + 1) =>
        (round (model := model) refs).eventTrace (path index))).flatten) ≤ _
      rw [List.ofFn_succ, List.flatten_cons, ResourcePool.ofList_append, ResourcePool.scale_succ]
      exact add_le_add (round_pool_le refs (path 0)) (induction (fun index => path index.succ))

/-- Every actual mask path fits the given capacity's native-coordinate budget. -/
lemma code_pool_le (refs : Refs ctx width) (path : (code (model := model) refs).Path) :
    (code (model := model) refs).resourcePool path ≤ eventBudget (model := model) width := by
  change ResourcePool.ofList
    ((initialization (model := model) refs).eventTrace path.1 ++
      (Circuit.iterate width (round (model := model) refs)).eventTrace path.2) ≤ _
  rw [ResourcePool.ofList_append]
  exact add_le_add (initialization_pool_le refs path.1) (slots_pool_le refs width path.2)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Capacity.Mask
