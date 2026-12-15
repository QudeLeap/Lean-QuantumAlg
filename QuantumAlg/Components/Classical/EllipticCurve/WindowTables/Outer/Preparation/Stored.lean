/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Frame
import all QuantumAlg.Components.Classical.ConstantWord.Semantics
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Core.Execution.Classical.Composition.Record

/-!
# Paid loading of stored curve parameters into the outer table frame

Two native word copies load the actual input modulus and coefficient. The
existing increment then initializes the frame's one-cell from its actual
old value. The complete record is defined before any modulus specification,
environment or input state, and retains the service state and prior history.
No point, table, or window scheduling is introduced here.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer.Frame

noncomputable section

open Execution

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width rowCount : Nat}
  (frame : Frame ctx width rowCount)

/-- The entire widened modulus word is copied from its actual input reference. -/
def modulusCopy (modulus : CInputRef ctx (.unsignedWord (width + 1))) :
    ClassicalOp (.unsignedWord (width + 1)) (.unsignedWord (width + 1)) ctx ctx :=
  .wordUnary .copy (width + 1) ctx modulus frame.modulus

/-- The curve coefficient is copied at its original field width. -/
def coefficientCopy (coefficient : CInputRef ctx (.unsignedWord width)) :
    ClassicalOp (.unsignedWord width) (.unsignedWord width) ctx ctx :=
  .wordUnary .copy width ctx coefficient frame.curveA

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  (frame : Frame ctx width rowCount)
  (modulus : CInputRef ctx (.unsignedWord (width + 1)))
  (coefficient : CInputRef ctx (.unsignedWord width))

/-- Three paid native operations, with no numerical curve parameter in the code. -/
def initializeFrom : Circuit model ctx ctx :=
  .seq (BitWord.instruction (execution := model) (frame.modulusCopy modulus))
    (.seq (BitWord.instruction (execution := model) (frame.coefficientCopy coefficient))
      (BitWord.instruction (execution := model) (ConstantWord.incrementOp frame.one)))

/-- The same three actual steps retain every chronological path and intermediate Store. -/
def initializationFromRecord : Store ctx → Store ctx ×
    (frame.initializeFrom (model := model) modulus coefficient).Path :=
  Circuit.sequenceStoreRecord
    (BitWord.instruction (execution := model) (frame.modulusCopy modulus))
    (.seq (BitWord.instruction (execution := model) (frame.coefficientCopy coefficient))
      (BitWord.instruction (execution := model) (ConstantWord.incrementOp frame.one)))
    (BitWord.instructionStep (execution := model) (frame.modulusCopy modulus))
    (Circuit.sequenceStoreRecord
      (BitWord.instruction (execution := model) (frame.coefficientCopy coefficient))
      (BitWord.instruction (execution := model) (ConstantWord.incrementOp frame.one))
      (BitWord.instructionStep (execution := model) (frame.coefficientCopy coefficient))
      (BitWord.instructionStep (execution := model) (ConstantWord.incrementOp frame.one)))

/-- The actual initialization preserves all quantum-reference blocks and service history. -/
lemma initializeFrom_execute (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (frame.initializeFrom (model := model) modulus coefficient).execute
      environment Reference state = state.mapClassical (fun entry =>
        let result := frame.initializationFromRecord (model := model) modulus coefficient entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  apply Circuit.execute_sequenceStoreRecord
  · intro reference history _ initial
    exact BitWord.bitWord_instruction_execute (environment := environment) (execution := model)
      (frame.modulusCopy modulus) initial
  · apply Circuit.execute_sequenceStoreRecord
    · intro reference history _ initial
      exact BitWord.bitWord_instruction_execute (environment := environment) (execution := model)
        (frame.coefficientCopy coefficient) initial
    · intro reference history _ initial
      exact BitWord.bitWord_instruction_execute (environment := environment) (execution := model)
        (ConstantWord.incrementOp frame.one) initial

/-- Every actual path emits the two copies and one increment in their original order. -/
lemma initializeFrom_eventTrace
    (path : (frame.initializeFrom (model := model) modulus coefficient).Path) :
    (frame.initializeFrom (model := model) modulus coefficient).eventTrace path =
      [.classicalOperation (BitWord.selectedCoordinate (execution := model)
          (.wordUnary .copy (width + 1))),
        .classicalOperation (BitWord.selectedCoordinate (execution := model)
          (.wordUnary .copy width)), ConstantWord.incrementEvent model width] := by
  change (BitWord.instruction (execution := model) (frame.modulusCopy modulus)).eventTrace path.1 ++
    ((BitWord.instruction (execution := model) (frame.coefficientCopy coefficient)).eventTrace
      path.2.1 ++ (BitWord.instruction (execution := model)
        (ConstantWord.incrementOp frame.one)).eventTrace path.2.2) = _
  rw [BitWord.bitWord_instruction_eventTrace, BitWord.bitWord_instruction_eventTrace,
    BitWord.bitWord_instruction_eventTrace]
  rfl

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer.Frame
