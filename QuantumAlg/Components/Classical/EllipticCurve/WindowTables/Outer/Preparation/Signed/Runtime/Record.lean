/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Preparation.Signed.Record
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Sub.Correctness

/-!
# Complete records of actual stored-parameter signed preparation

The field specification occurs only in interpretation of the actual records.
The runtime subtraction and finite table code do not consume it. Both the
interpreter equation and returned-Store correspondence retain complete paths,
service states, arbitrary reference systems and prior histories.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular
open ClassicalRoutines.Modular.NativePower

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width baseCount : Nat}

/-- Actual shared subtraction and both real table loops consume their predecessor's full Store. -/
def tailRecord (frame : Frame ctx width (2 * (baseCount + 1))) (spec : ModulusSpec width)
    (scratch : Scratch ctx width) (environment : model.Environment) :
    Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
      (tail (model := model) frame scratch).Path :=
  Circuit.sequenceRecord
    (Field.Native.Shared.subIntoWord (.storage frame.zero.toCStorageRef)
      (rawY scratch.rawTarget) frame.modulus scratch.signedY)
    (pairedFamilies frame (rawX scratch.rawBase) (rawY scratch.rawBase)
      (rawX scratch.rawTarget) (.storage scratch.signedY.toCStorageRef))
    (Circuit.preserveHiddenRecord
      (Field.Native.Shared.subIntoWordStep (environment := environment)
        (.storage frame.zero.toCStorageRef) (rawY scratch.rawTarget) frame.modulus scratch.signedY))
    (frame.pairedFamiliesRecord spec (rawX scratch.rawBase) (rawY scratch.rawBase)
      (rawX scratch.rawTarget) (.storage scratch.signedY.toCStorageRef) environment)

/-- The same runtime tail has its exact interpreter equation for every input density block. -/
lemma tail_execute (frame : Frame ctx width (2 * (baseCount + 1))) (spec : ModulusSpec width)
    (scratch : Scratch ctx width) (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (tail (model := model) frame scratch).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := tailRecord frame spec scratch environment (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) := by
  apply Circuit.execute_sequenceRecord
  · intro reference history historyFinite initial
    exact (Field.Native.Shared.sharedSubIntoWord_execute (environment := environment)
      (.storage frame.zero.toCStorageRef) (rawY scratch.rawTarget) frame.modulus scratch.signedY
      reference initial).trans (ExecutionState.executionState_mapClassical_congr _ rfl)
  · exact frame.preparePairedFamilies_execute spec (rawX scratch.rawBase) (rawY scratch.rawBase)
      (rawX scratch.rawTarget) (.storage scratch.signedY.toCStorageRef) environment

/-- Both paid unpacks feed the actual stored-modulus tail with their full chronological record. -/
def callbackRecord {outer inner : RuntimeCtx model.kind}
    (frame : Frame outer width (2 * (baseCount + 1))) (spec : ModulusSpec width)
    (base target : CInputRef outer (PointShape width))
    (cells : Cells inner (scratchShapes width)) (distinct : cells.Distinct)
    (lift : Transport outer inner) (separated : cells.TransportSeparated lift)
    (environment : model.Environment) :
    Store inner × model.HiddenState → (Store inner × model.HiddenState) ×
      (callbackBody (model := model) frame base target cells distinct lift separated).Path :=
  twoUnpackThenRecord (lift.liftInput base) (lift.liftInput target)
    (scratchOfCells cells).rawBase (scratchOfCells cells).rawTarget
    (tail (frame.transport lift) (scratchOfCells cells))
    (tailRecord (frame.transport lift) spec (scratchOfCells cells) environment)

/-- No field parameter is used by the program in this complete arbitrary-reference equation. -/
lemma callback_execute {outer inner : RuntimeCtx model.kind}
    (frame : Frame outer width (2 * (baseCount + 1))) (spec : ModulusSpec width)
    (base target : CInputRef outer (PointShape width))
    (cells : Cells inner (scratchShapes width)) (distinct : cells.Distinct)
    (lift : Transport outer inner) (separated : cells.TransportSeparated lift)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State inner Reference (model.HiddenState × History)) :
    (callbackBody (model := model) frame base target cells distinct lift separated).execute
      environment Reference state = state.mapClassical (fun entry =>
        let result := callbackRecord frame spec base target cells distinct lift separated
          environment (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) := by
  exact twoUnpackThen_execute (lift.liftInput base) (lift.liftInput target)
    (scratchOfCells cells).rawBase (scratchOfCells cells).rawTarget
    (tail (frame.transport lift) (scratchOfCells cells)) environment
    (tailRecord (frame.transport lift) spec (scratchOfCells cells) environment)
    (tail_execute (frame.transport lift) spec (scratchOfCells cells) environment) Reference state

private lemma word_eq_of_toNat_eq {size : Nat} (first second : CShape.Word size)
    (same : first.toNat = second.toNat) : first = second := by
  cases first with
  | unsignedWord first =>
    cases second with
    | unsignedWord second => exact congrArg CShape.Value.unsignedWord (Fin.ext same)

/-- Reading the same actual modulus gives the same total finite-word subtraction Store. -/
lemma subtraction_store_eq (spec : ModulusSpec width)
    (left right : CInputRef ctx (.unsignedWord width))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) (environment : model.Environment)
    (before : Store ctx)
    (modulusValue : (before.read (wordRead modulus)).toNat = spec.modulus) :
    (Field.Native.Shared.subIntoWordStep (environment := environment)
      left right modulus output before).1 =
        (Field.Native.subIntoWordStep (environment := environment)
          spec left right output before).1 := by
  have modulusWord : before.read (wordRead modulus) = Field.Native.subtractionModulusWord spec :=
    word_eq_of_toNat_eq _ _
      (modulusValue.trans (Field.Native.subtractionModulusWord_toNat spec).symm)
  rw [Field.Native.Shared.sharedSubIntoWordStep_store, Field.Native.subIntoWordStep_store]
  change before.write output (Field.Native.Shared.subValue (before.read left) (before.read right)
    (before.read (wordRead modulus))) = _
  rw [modulusWord]
  rfl

/-- The returned Store agrees with the proved signed-row values using the same copied modulus. -/
lemma callbackRecord_store_eq {outer inner : RuntimeCtx model.kind}
    (frame : Frame outer width (2 * (baseCount + 1))) (spec : ModulusSpec width)
    (base target : CInputRef outer (PointShape width))
    (cells : Cells inner (scratchShapes width)) (distinct : cells.Distinct)
    (lift : Transport outer inner) (separated : cells.TransportSeparated lift)
    (environment : model.Environment) (before : Store inner × model.HiddenState)
    (modulusValue :
      (before.1.read (lift.liftInput (wordRead frame.modulus))).toNat = spec.modulus) :
    (callbackRecord frame spec base target cells distinct lift separated environment before).1.1 =
      (Signed.callbackRecord frame spec base target cells distinct lift separated
        environment before).1.1 := by
  let scratch := scratchOfCells cells
  let localFrame := frame.transport lift
  let unpacked := twoUnpackStore (lift.liftInput base) (lift.liftInput target)
    scratch.rawBase scratch.rawTarget before.1
  have avoids := scratch_avoids_original lift cells separated (wordRead frame.modulus)
  have modulusRead := twoUnpackStore_read_other (lift.liftInput base) (lift.liftInput target)
    scratch.rawBase scratch.rawTarget before.1 (lift.liftInput (wordRead frame.modulus))
    avoids.1 avoids.2.1
  have loaded : (unpacked.read (wordRead localFrame.modulus)).toNat = spec.modulus :=
    (congrArg CShape.Value.toNat modulusRead).trans modulusValue
  rw [Signed.callbackRecord_store]
  unfold callbackRecord
  rw [twoUnpackThenRecord_state]
  unfold tailRecord
  change (localFrame.pairedFamiliesRecord spec (rawX scratch.rawBase) (rawY scratch.rawBase)
    (rawX scratch.rawTarget) (.storage scratch.signedY.toCStorageRef) environment
      ((Field.Native.Shared.subIntoWordStep (environment := environment)
        (.storage localFrame.zero.toCStorageRef) (rawY scratch.rawTarget) localFrame.modulus
          scratch.signedY unpacked).1, before.2)).1.1 = _
  rw [subtraction_store_eq spec _ _ _ _ environment unpacked loaded]

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime
