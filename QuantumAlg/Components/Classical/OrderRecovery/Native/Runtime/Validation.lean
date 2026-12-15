/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.OrderRecovery.Native.Validation
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Borrowed.Execution

/-!
# Stored-candidate validation with a runtime modulus

The real extended modulus and base references feed the runtime power program.
The original three stored comparisons then test positive candidate and
modular return. Both the exponent path and all actual comparison values remain
in the same execution record; no modulus specification selects the program.
-/

namespace QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime

open Modular.NativePower.Runtime

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {modulusWidth candidateWidth : Nat}

/-- The complete candidate validation invokes native power and the three actual comparisons. -/
def validate (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (candidate zero : CInputRef ctx (.unsignedWord candidateWidth))
    (one : CInputRef ctx (.unsignedWord modulusWidth))
    (power : CWriteRef ctx (.unsignedWord modulusWidth))
    (positive valid : CWriteRef ctx .bit) : Circuit model ctx ctx :=
  .seq (Borrowed.into (model := model) modulus base candidate power)
    (validationChecks (model := model) zero candidate (cellRead power) one positive valid)

/-- The actual power path and comparison writes determine the complete validation record. -/
def validateStep (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (candidate zero : CInputRef ctx (.unsignedWord candidateWidth))
    (one : CInputRef ctx (.unsignedWord modulusWidth))
    (power : CWriteRef ctx (.unsignedWord modulusWidth))
    (positive valid : CWriteRef ctx .bit) (store : Store ctx) :
    Store ctx × (validate (model := model) modulus base candidate zero one power
      positive valid).Path :=
  let powered := Borrowed.intoStep (model := model)
    modulus base candidate power store
  let checked := validationChecksStep (model := model) zero candidate (cellRead power) one
    positive valid powered.1
  (checked.1, (powered.2, checked.2))

/-- The actual interpreter composes source-word power with its real stored comparisons. -/
lemma nativeValidation_execute (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (candidate zero : CInputRef ctx (.unsignedWord candidateWidth))
    (one : CInputRef ctx (.unsignedWord modulusWidth))
    (power : CWriteRef ctx (.unsignedWord modulusWidth))
    (positive valid : CWriteRef ctx .bit) {environment : model.Environment}
    (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (validate (model := model) modulus base candidate zero one power
      positive valid).execute environment Reference state =
      state.mapClassical (fun entry =>
        ((validateStep (model := model) modulus base candidate zero one power
          positive valid entry.1).1,
          (entry.2.1, (entry.2.2,
            (validateStep (model := model) modulus base candidate zero one power
          positive valid entry.1).2)))) := by
  simp only [validate, validationChecks, Circuit.execute_seq,
    Borrowed.nativePower_into_execute, BitWord.bitWord_instruction_execute,
    State.mapHistory, ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  congr 1
  exact Subsingleton.elim _ _

/-- Validation preserves every actual borrowed classical value before any branch is chosen. -/
lemma nativeValidation_borrowed_values (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (candidate zero : CInputRef ctx (.unsignedWord candidateWidth))
    (one : CInputRef ctx (.unsignedWord modulusWidth))
    (power : CWriteRef ctx (.unsignedWord modulusWidth))
    (positive valid : CWriteRef ctx .bit) (store : Store ctx) :
    (validateStep (model := model) modulus base candidate zero one power
          positive valid store).1.readBorrowedClassical =
      store.readBorrowedClassical := by
  simp only [validateStep, validationChecksStep, BitWord.instructionStep,
    Store.readBorrowedClassical_applyOp,
    Borrowed.nativePower_into_borrowed_values]

/-- The actual validation trace appends exactly the three real checks to native power. -/
lemma nativeValidation_eventTrace (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (candidate zero : CInputRef ctx (.unsignedWord candidateWidth))
    (one : CInputRef ctx (.unsignedWord modulusWidth))
    (power : CWriteRef ctx (.unsignedWord modulusWidth))
    (positive valid : CWriteRef ctx .bit)
    (path : (validate (model := model) modulus base candidate zero one power
      positive valid).Path) :
    (validate (model := model) modulus base candidate zero one power
      positive valid).eventTrace path =
      (Borrowed.into (model := model) modulus base candidate power).eventTrace
        path.1 ++
        [.classicalOperation (BitWord.selectedCoordinate (execution := model)
            (.wordBinary .lessThan candidateWidth)),
          .classicalOperation (BitWord.selectedCoordinate (execution := model)
            (.wordBinary .equal modulusWidth)),
          .classicalOperation (BitWord.selectedCoordinate (execution := model)
            (.bit .and))] := by
  simp only [validate, validationChecks, Circuit.eventTrace, BitWord.bitWord_instruction_eventTrace]
  rfl

/-- The real checks add three dependent unit-time instructions to the actual power path. -/
lemma nativeValidation_unitDepth (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (candidate zero : CInputRef ctx (.unsignedWord candidateWidth))
    (one : CInputRef ctx (.unsignedWord modulusWidth))
    (power : CWriteRef ctx (.unsignedWord modulusWidth))
    (positive valid : CWriteRef ctx .bit)
    (path : (validate (model := model) modulus base candidate zero one power
      positive valid).Path) :
    (validate (model := model) modulus base candidate zero one power
      positive valid).depth (fun _ => 1) path =
      (Borrowed.into (model := model) modulus base candidate power).depth
        (fun _ => 1) path.1 + 3 := by
  rcases path with ⟨powerPath, positivePath, returnPath, validPath⟩
  simp only [validate, validationChecks, Circuit.depth_seq, BitWord.bitWord_instruction_depth]

/-- The actual validator jointly restores every borrowed cell and external reference block. -/
lemma nativeValidation_borrowedRestored
    (modulus : CInputRef ctx (.unsignedWord (modulusWidth + 1)))
    (base : CInputRef ctx (.canonicalResidue modulusWidth))
    (candidate zero : CInputRef ctx (.unsignedWord candidateWidth))
    (one : CInputRef ctx (.unsignedWord modulusWidth))
    (power : CWriteRef ctx (.unsignedWord modulusWidth))
    (positive valid : CWriteRef ctx .bit) {environment : model.Environment}
    (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (validate (model := model) modulus base candidate zero one power
      positive valid).BorrowedRestored
      Reference state
      ((validate (model := model) modulus base candidate zero one power positive valid).execute
        environment Reference state) := by
  rw [Circuit.BorrowedRestored, observeBorrowedAfter_sameContext, nativeValidation_execute]
  refine Eq.trans ?_ (observeBorrowed_mapClassical (ctx := ctx) (Reference := Reference)
    (H := model.HiddenState × History)
    (K := model.HiddenState ×
      (History × (validate (model := model) modulus base candidate zero one power
        positive valid).Path)) state
    (fun entry =>
      let next := validateStep (model := model) modulus base candidate zero one power
        positive valid entry.1
      (next.1, (entry.2.1, (entry.2.2, next.2))))
    (fun entry => nativeValidation_borrowed_values modulus base candidate zero one power
      positive valid entry.1))
  congr 1
  congr 1
  exact Subsingleton.elim _ _


end

end QuantumAlg.ClassicalRoutines.OrderRecovery.Native.Runtime
