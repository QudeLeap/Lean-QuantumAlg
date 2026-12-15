/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime.Retained
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Space.Arithmetic
import all QuantumAlg.Core.Execution.Classical.Retained.Bounds

/-!
# Live space of actual stored-parameter signed preparation

Both finite base families reuse the same arithmetic scratch. The two raw
points and signed coordinate remain charged throughout their lexical scope.
The retained entry includes every real table cell and all original caller
roles in both its resident and auxiliary peaks.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime

open Execution ClassicalWorkspace
open WindowTables.Outer.LiveSpace

noncomputable section

/-- All three actual unpacking temporaries surround the shared arithmetic scratch. -/
def additionalSpace (kind : ProblemKind) (width : Nat) : SpacePool kind :=
  ((scratchShapes width).map SpacePool.ofShape).sum + coefficientScratchSpace kind width

/-- Actual retained tables and lexical scratch are independent of runtime numerical inputs. -/
def retainedSpace (kind : ProblemKind) (width baseCount : Nat) : SpacePool kind :=
  additionalSpace kind width +
    ((sharedShapes width (2 * (baseCount + 1))).map SpacePool.ofShape).sum

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width length baseCount : Nat}

private lemma runtimeSlot_space (op : RowInstruction ctx width length)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1))) :
    Bound (coefficientScratchSpace model.kind width)
      (op.runtimeCircuit (model := model) modulus) := by
  cases op with
  | add left right output => exact LiveSpace.add _ _ _ _
  | sub left right output => exact LiveSpace.sub _ _ _ _
  | multiply left right output => exact LiveSpace.multiply _ _ _ _
  | coefficient input output => exact LiveSpace.sharedCoefficient _ _ _
  | write array index input => exact (LiveSpace.instruction _).mono zero_le

private lemma runtimeDouble_space (frame : CoordinateFrame ctx width length)
    (source destination : Fin length) :
    Bound (coefficientScratchSpace model.kind width)
      (frame.runtimeDoubleCircuit (model := model) source destination) :=
  LiveSpace.range _ _ _ (fun _ => runtimeSlot_space _ _)

private lemma runtimeStep_space (frame : CoordinateFrame ctx width length)
    (source destination : Fin length) :
    Bound (coefficientScratchSpace model.kind width)
      (frame.runtimeBaseStep (model := model) source destination) :=
  LiveSpace.seq _ _ _ (runtimeDouble_space frame _ _)
    (LiveSpace.range _ _ _ (fun _ => runtimeDouble_space frame _ _))

private lemma runtimeBases_space (frame : CoordinateFrame ctx width length)
    (firstX firstY : CInputRef ctx (.unsignedWord width))
    (rows : Fin (baseCount + 1) → Fin length) :
    Bound (coefficientScratchSpace model.kind width)
      (frame.runtimePrepareBasesAt (model := model) firstX firstY rows) :=
  LiveSpace.seq _ _ _
    (LiveSpace.seq _ _ _ ((LiveSpace.instruction _).mono zero_le)
      ((LiveSpace.instruction _).mono zero_le))
    (LiveSpace.range _ _ _ (fun _ => runtimeStep_space frame _ _))

private lemma paired_space (frame : Frame ctx width (2 * (baseCount + 1)))
    (firstX firstY secondX secondY : CInputRef ctx (.unsignedWord width)) :
    Bound (coefficientScratchSpace model.kind width)
      (pairedFamilies (model := model) frame firstX firstY secondX secondY) :=
  LiveSpace.seq _ _ _ (runtimeBases_space frame.coordinates _ _ _)
    (runtimeBases_space frame.coordinates _ _ _)

/-- Every real scope path retains both raw points while sharing arithmetic scratch. -/
lemma scope_space (frame : Frame ctx width (2 * (baseCount + 1)))
    (base target : CInputRef ctx (PointShape width)) :
    Bound (additionalSpace model.kind width) (scope (model := model) frame base target) := by
  apply LiveSpace.allocate (Transport.id ctx) (scratchShapes width)
    (callbackBody frame base target) (coefficientScratchSpace model.kind width)
  intro inner cells distinct lift separated
  apply LiveSpace.seq
  · exact (LiveSpace.instruction _).mono zero_le
  · apply LiveSpace.seq
    · exact (LiveSpace.instruction _).mono zero_le
    · exact LiveSpace.seq _ _ _ (LiveSpace.sub _ _ _ _) (paired_space _ _ _ _ _)

/-- Copying actual p/a adds no storage beyond the same lexical runtime preparation. -/
lemma prepareFrom_space (frame : Frame ctx width (2 * (baseCount + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (coefficient : CInputRef ctx (.unsignedWord width))
    (base target : CInputRef ctx (PointShape width)) :
    Bound (additionalSpace model.kind width)
      (prepareFrom (model := model) frame modulus coefficient base target) := by
  apply LiveSpace.seq
  · exact LiveSpace.seq _ _ _ ((LiveSpace.instruction _).mono zero_le)
      (LiveSpace.seq _ _ _ ((LiveSpace.instruction _).mono zero_le)
        ((LiveSpace.instruction _).mono zero_le))
  · exact scope_space frame base target

/-- Every allocated retained table cell and every original caller role is counted as resident. -/
lemma retainPrepareFrom_resident (baseCount : Nat)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (coefficient : CInputRef ctx (.unsignedWord width))
    (base target : CInputRef ctx (PointShape width))
    (path : (retainPrepareFrom (model := model) baseCount modulus coefficient base target).Path) :
    (retainPrepareFrom (model := model) baseCount modulus coefficient
      base target).peakResidentSpace path ≤
        retainedSpace model.kind width baseCount + ctx.residentSpace := by
  let shapes := sharedShapes width (2 * (baseCount + 1))
  let lift := RetainedCells.transport ctx shapes
  let continuation := prepareFrom (model := model) (retainedFrame ctx width baseCount)
    (lift.liftInput modulus) (lift.liftInput coefficient)
    (lift.liftInput base) (lift.liftInput target)
  have whole := Circuit.peakResidentSpace_seq
    (RetainedCells.allocate (model := model) ctx shapes) continuation path
  refine whole.le.trans (SpacePool.max_le ?_ ?_)
  · have allocation := RetainedCells.allocate_peakResidentSpace ctx
      (sharedShapes width (2 * (baseCount + 1))) path.1
    rw [RetainedCells.context_residentSpace] at allocation
    exact allocation.trans (by
      intro axis
      simp only [retainedSpace, Pi.add_apply]
      omega)
  · have prepared := (prepareFrom_space (model := model)
      (retainedFrame ctx width baseCount) _ _ _ _ path.2).1
    rw [RetainedCells.context_residentSpace] at prepared
    exact prepared.trans_eq (by simp only [retainedSpace, add_assoc])

/-- The real retained cells remain charged in the auxiliary peak after scratch release. -/
lemma retainPrepareFrom_auxiliary (baseCount : Nat)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (coefficient : CInputRef ctx (.unsignedWord width))
    (base target : CInputRef ctx (PointShape width))
    (path : (retainPrepareFrom (model := model) baseCount modulus coefficient base target).Path) :
    (retainPrepareFrom (model := model) baseCount modulus coefficient
      base target).peakAuxiliarySpace path ≤
        retainedSpace model.kind width baseCount + ctx.auxiliarySpace := by
  let shapes := sharedShapes width (2 * (baseCount + 1))
  let lift := RetainedCells.transport ctx shapes
  let continuation := prepareFrom (model := model) (retainedFrame ctx width baseCount)
    (lift.liftInput modulus) (lift.liftInput coefficient)
    (lift.liftInput base) (lift.liftInput target)
  have whole := Circuit.peakAuxiliarySpace_seq
    (RetainedCells.allocate (model := model) ctx shapes) continuation path
  refine whole.le.trans (SpacePool.max_le ?_ ?_)
  · have allocation := RetainedCells.allocate_peakAuxiliarySpace ctx
      (sharedShapes width (2 * (baseCount + 1))) path.1
    rw [RetainedCells.context_auxiliarySpace] at allocation
    exact allocation.trans (by
      intro axis
      simp only [retainedSpace, Pi.add_apply]
      omega)
  · have prepared := (prepareFrom_space (model := model)
      (retainedFrame ctx width baseCount) _ _ _ _ path.2).2
    rw [RetainedCells.context_auxiliarySpace] at prepared
    exact prepared.trans_eq (by simp only [retainedSpace, add_assoc])

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime
