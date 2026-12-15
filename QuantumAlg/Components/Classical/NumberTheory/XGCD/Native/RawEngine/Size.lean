/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.NumberTheory.XGCD.Native.RawEngine
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Size

/-!
# Static size of the native extended-Euclidean engine

The fixed initialization, guarded step and final copies are stored once.
The width-derived iteration count does not duplicate the loop body. Both
conditional arms and all twelve persistent or step-local scopes count.
-/

namespace QuantumAlg.ClassicalRoutines.NumberTheory.XGCD.Native

open Execution ClassicalWorkspace

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- Six instructions and their five sequencing nodes form the initializer. -/
lemma xgcdNativeInitialization_size (cells : Cells ctx (stateShapes width))
    (input : CInputRef ctx (.product (.unsignedWord width) (.unsignedWord width)))
    (zero : CInputRef ctx (.unsignedWord width)) :
    (initializationBody (model := model) cells input zero).size = 11 := rfl

/-- Fourteen arithmetic instructions and thirteen sequencing nodes form one active step. -/
lemma xgcdNativeActiveBody_size (cells : Cells ctx (stateShapes width))
    (scratch : Cells ctx (activeScratchShapes width))
    (zero : CInputRef ctx (.unsignedWord width)) :
    (activeBody (model := model) cells scratch zero).size = 27 := rfl

private lemma scopedActive_size (cells : Cells ctx (stateShapes width))
    (zero : CInputRef ctx (.unsignedWord width)) :
    (scopedActive (model := model) cells zero).size = 31 := by
  exact withCells_size ctx (activeScratchShapes width)
    (fun scratch _ transport _ => activeBody (model := model)
      (transportCells transport cells) scratch (transport.liftInput zero))
    27 (fun scratch _ transport _ => xgcdNativeActiveBody_size
      (transportCells transport cells) scratch (transport.liftInput zero))

/-- The conditional retains both the scoped arithmetic arm and the identity arm. -/
lemma xgcdNativeGuardedActive_size (cells : Cells ctx (stateShapes width))
    (zero : CInputRef ctx (.unsignedWord width)) :
    (guardedActive (model := model) cells zero).size = 33 := by
  change 1 + (scopedActive (model := model) cells zero).size + 1 = 33
  rw [scopedActive_size]

/-- Three result copies and their two sequence nodes are retained in the syntax. -/
lemma xgcdNativeCopyRawOutputs_size (cells : Cells ctx (stateShapes width))
    (outputs : RawOutputs ctx width) :
    (copyRawOutputs (model := model) cells outputs).size = 5 := rfl

/-- Initialization, one stored iteration body, and all three output copies contribute. -/
lemma xgcdNativeScheduledRawBody_size (cells : Cells ctx (stateShapes width))
    (input : CInputRef ctx (.product (.unsignedWord width) (.unsignedWord width)))
    (zero : CInputRef ctx (.unsignedWord width)) (outputs : RawOutputs ctx width) :
    (scheduledRawBody (model := model) cells input zero outputs).size = 52 := by
  change 1 + (initializationBody (model := model) cells input zero).size +
    (1 + (1 + (guardedActive (model := model) cells zero).size) +
      (copyRawOutputs (model := model) cells outputs).size) = _
  rw [xgcdNativeInitialization_size, xgcdNativeGuardedActive_size, xgcdNativeCopyRawOutputs_size]

private lemma rawState_size
    (input : CInputRef ctx (.product (.unsignedWord width) (.unsignedWord width)))
    (zero : CInputRef ctx (.unsignedWord width)) (outputs : RawOutputs ctx width) :
    (withRawState (model := model) input zero outputs).size = 59 := by
  exact withCells_size ctx (stateShapes width)
    (fun cells _ transport _ => scheduledRawBody (model := model) cells
      (transport.liftInput input) (transport.liftInput zero) (outputs.transport transport))
    52 (fun cells _ transport _ => xgcdNativeScheduledRawBody_size cells
      (transport.liftInput input) (transport.liftInput zero) (outputs.transport transport))

/-- Eight enclosing workspace scopes surround the complete fixed schedule. -/
lemma xgcdNativeRawEngine_size
    (input : CInputRef ctx (.product (.unsignedWord width) (.unsignedWord width)))
    (outputs : RawOutputs ctx width) :
    (rawEngine (model := model) input outputs).size = 60 := by
  change 1 + (withRawState (model := model) _ _ _).size = 60
  exact congrArg (Nat.add 1) (rawState_size _ _ _)

end

end QuantumAlg.ClassicalRoutines.NumberTheory.XGCD.Native
